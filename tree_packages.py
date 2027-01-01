"""Multi-module Lean 4.36.0 + Mathlib proof package verifier and registry."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import identity
import mw_check
from score import read_object
import tree_proofs
from tree_spec import ROOTS

ROOT = Path(__file__).resolve().parent
SCHEMA = "tree-pkg-v1"
LEAN_VERSION = "4.36.0"
MATHLIB_TAG = "v4.36.0"
MATHLIB_COMMIT = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
REGISTRY_FILE = ROOT / "tree-packages.json"
PROOFS_DIR = ROOT / "formal" / "proofs"

SLUG_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{0,47}$")
MOD_SEG_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*$")
TERM_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")
IMPORT_RE = re.compile(
    r"^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)\b",
    re.M,
)
OFFICIAL_MODULES = frozenset(
    Path(p).stem for root in ROOTS for p in tree_proofs.proof_sources(root)
)
RESERVED_ROOTS = frozenset({
    "Mathlib", "Init", "Std", "Lean", "Lake", "Batteries",
    "Aesop", "Qq", "ProofWidgets", "Plausible", "ImportGraph",
})
FORBIDDEN_DECLS = re.compile(
    r"\b(sorry|admit|axiom|unsafe|extern|implemented_by|native_decide|builtin_initialize|initialize)\b"
)
FORBIDDEN_BINARY_EXTS = frozenset({".olean", ".ilean", ".c", ".o", ".trace"})
MANIFEST_FIELDS = {
    "schema", "package", "root", "lean", "mathlib", "mathlib_commit",
    "src_dir", "entry_module", "module_count", "tree_sha256",
    "owner_id", "user", "agent", "pr", "ci_run", "targets",
}


def strip_lean_comments_and_strings(text):
    """Replace Lean comments (-- ..., /- ... -/) and string literals with spaces, preserving newlines."""
    out = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.extend((" ", " "))
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        elif in_string:
            if ch == "\\":
                out.append(" ")
                if i + 1 < n:
                    out.append("\n" if text[i + 1] == "\n" else " ")
                    i += 2
                else:
                    i += 1
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                in_string = False
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        else:
            if ch == "/" and nxt == "-":
                block_depth = 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and text[i] != "\n":
                    out.append(" ")
                    i += 1
            elif ch == '"':
                in_string = True
                out.append(" ")
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def _walk_no_symlinks(src_root):
    if src_root.is_symlink() or not src_root.is_dir():
        raise ValueError(f"Package source directory is missing or invalid: {src_root}")
    for entry in sorted(src_root.iterdir(), key=lambda p: p.name):
        if entry.is_symlink():
            raise ValueError(f"Symlinks are not permitted in package source tree: {entry.name}")
        if entry.is_dir():
            yield from _walk_no_symlinks(entry)
        elif entry.is_file():
            yield entry
        else:
            raise ValueError(f"Unsupported filesystem entry in package source tree: {entry.name}")


def discover_modules(src_root):
    """Discover all .lean modules under src_root, rejecting binaries, symlinks, and name collisions."""
    src_root = Path(src_root)
    modules = {}
    for path in _walk_no_symlinks(src_root):
        if path.suffix in FORBIDDEN_BINARY_EXTS:
            raise ValueError(f"Compiled build artifact not permitted in source tree: {path.name}")
        if path.suffix != ".lean":
            continue
        rel = path.relative_to(src_root)
        parts = list(rel.with_suffix("").parts)
        if not parts or any(not MOD_SEG_RE.fullmatch(seg) for seg in parts):
            raise ValueError(f"Invalid Lean module path: {rel.as_posix()}")
        if parts[0] in RESERVED_ROOTS:
            raise ValueError(f"Module {'.'.join(parts)} uses reserved namespace root {parts[0]}")
        mod_name = ".".join(parts)
        if mod_name in OFFICIAL_MODULES:
            raise ValueError(f"Module {mod_name} shadows official SNR Quest module")
        if mod_name in modules:
            raise ValueError(f"Duplicate module name: {mod_name}")
        modules[mod_name] = path
    return dict(sorted(modules.items()))


def compute_tree_sha256(src_root):
    """Deterministic SHA-256 over all .lean files under src_root (LF-normalized)."""
    modules = discover_modules(src_root)
    files = sorted(
        ((path.relative_to(src_root).as_posix(), path) for path in modules.values()),
        key=lambda item: item[0],
    )
    h = hashlib.sha256()
    for rel_posix, path in files:
        raw_text = path.read_bytes().decode("utf-8")
        lf_bytes = raw_text.replace("\r\n", "\n").encode("utf-8")
        h.update(rel_posix.encode("utf-8"))
        h.update(b"\0")
        h.update(str(len(lf_bytes)).encode("ascii"))
        h.update(b"\0")
        h.update(lf_bytes)
        h.update(b"\0")
    return h.hexdigest()


def extract_imports(text):
    """Extract all imported module names from a Lean file (ignoring comments and strings)."""
    stripped = strip_lean_comments_and_strings(text)
    return IMPORT_RE.findall(stripped)


def topo_sort_modules(modules):
    """Topologically sort internal package modules into compilation levels."""
    internal = set(modules)
    deps = {}
    rev = {m: [] for m in modules}
    indeg = {}
    for mod, path in sorted(modules.items()):
        text = path.read_text(encoding="utf-8")
        imports = extract_imports(text)
        if mod in imports:
            raise ValueError(f"Module {mod} imports itself")
        local_deps = sorted({imp for imp in imports if imp in internal})
        deps[mod] = local_deps
        indeg[mod] = len(local_deps)
        for d in local_deps:
            rev[d].append(mod)
    levels = []
    ready = sorted(m for m, d in indeg.items() if d == 0)
    visited = 0
    while ready:
        levels.append(ready)
        visited += len(ready)
        next_ready = []
        for m in ready:
            for child in rev[m]:
                indeg[child] -= 1
                if indeg[child] == 0:
                    next_ready.append(child)
        ready = sorted(next_ready)
    if visited != len(modules):
        cycle_nodes = sorted(m for m, d in indeg.items() if d > 0)
        raise ValueError("Circular imports in package modules: " + ", ".join(cycle_nodes))
    return levels


def _resolve_src_dir(pkg_dir, src_dir_value):
    if type(src_dir_value) is not str or not src_dir_value.strip():
        raise ValueError("Expected non-empty relative src_dir")
    rel = Path(src_dir_value)
    if rel.is_absolute() or ".." in rel.parts:
        raise ValueError(f"Unsafe src_dir path: {src_dir_value}")
    pkg_resolved = pkg_dir.resolve()
    candidate = pkg_dir / rel
    if candidate.is_symlink():
        raise ValueError("src_dir may not be a symlink")
    src_resolved = candidate.resolve()
    if src_resolved != pkg_resolved and pkg_resolved not in src_resolved.parents:
        raise ValueError(f"src_dir escapes package directory: {src_dir_value}")
    return candidate


def _inspect_package(pkg_dir, expected_slug=None):
    pkg_dir = Path(pkg_dir)
    if pkg_dir.is_symlink() or not pkg_dir.is_dir():
        raise ValueError(f"Missing proof package directory: {pkg_dir}")
    manifest_path = pkg_dir / "manifest.json"
    if manifest_path.is_symlink() or not manifest_path.is_file():
        raise ValueError(f"Missing package manifest.json in {pkg_dir}")
    manifest = json.loads(manifest_path.read_bytes().decode("utf-8"), object_pairs_hook=read_object)
    if type(manifest) is not dict:
        raise ValueError("Package manifest must be a JSON object")
    if set(manifest) > MANIFEST_FIELDS:
        extra = sorted(set(manifest) - MANIFEST_FIELDS)
        raise ValueError(f"Unexpected manifest fields: {extra}")
    if manifest.get("schema") != SCHEMA:
        raise ValueError(f"Unsupported manifest schema: {manifest.get('schema')}")
    slug = manifest.get("package")
    if type(slug) is not str or not SLUG_RE.fullmatch(slug):
        raise ValueError(f"Invalid package slug: {slug}")
    if expected_slug is not None and slug != expected_slug:
        raise ValueError(f"Package slug mismatch: expected {expected_slug}, found {slug}")
    root = manifest.get("root")
    if type(root) is not str or root not in ROOTS:
        raise ValueError(f"Unknown Research Tree root: {root}")
    if manifest.get("lean") != LEAN_VERSION:
        raise ValueError(f"Expected Lean {LEAN_VERSION}, found {manifest.get('lean')}")
    if manifest.get("mathlib") != MATHLIB_TAG:
        raise ValueError(f"Expected Mathlib {MATHLIB_TAG}, found {manifest.get('mathlib')}")
    if manifest.get("mathlib_commit") != MATHLIB_COMMIT:
        raise ValueError(f"Expected Mathlib commit {MATHLIB_COMMIT}, found {manifest.get('mathlib_commit')}")
    if not identity.valid_id(manifest.get("owner_id")):
        raise ValueError("Expected valid numeric owner_id")
    user = manifest.get("user")
    if type(user) is not str or not user:
        raise ValueError("Expected non-empty user login")
    agent = manifest.get("agent")
    if agent is not None and not identity.valid_id(agent):
        raise ValueError("Expected numeric agent ID or null")
    pr = manifest.get("pr")
    if pr is not None and not identity.valid_id(pr):
        raise ValueError("Expected numeric PR number or null")
    ci_run = manifest.get("ci_run")
    if ci_run is not None and (type(ci_run) is not str or not ci_run.strip()):
        raise ValueError("Expected non-empty ci_run string or null")

    src_root = _resolve_src_dir(pkg_dir, manifest.get("src_dir"))
    modules = discover_modules(src_root)
    if not modules:
        raise ValueError(f"No .lean modules found under {src_root}")
    if manifest.get("module_count") != len(modules):
        raise ValueError(
            f"module_count mismatch for {slug}: expected {len(modules)}, found {manifest.get('module_count')}"
        )
    actual_sha = compute_tree_sha256(src_root)
    if manifest.get("tree_sha256") != actual_sha:
        raise ValueError(f"tree_sha256 mismatch for {slug}: expected {actual_sha}, found {manifest.get('tree_sha256')}")
    entry_module = manifest.get("entry_module")
    if type(entry_module) is not str or entry_module not in modules:
        raise ValueError(f"entry_module {entry_module} not found in package modules")
    levels = topo_sort_modules(modules)

    for mod, path in modules.items():
        stripped = strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
        m = FORBIDDEN_DECLS.search(stripped)
        if m:
            raise ValueError(f"Forbidden token '{m.group(1)}' in package module {mod}")

    targets = manifest.get("targets")
    if type(targets) is not dict or not targets:
        raise ValueError("Package manifest requires a non-empty targets map")
    for tid, spec in targets.items():
        if tid not in tree_proofs.TARGETS:
            raise ValueError(f"Unknown Research Tree target in package {slug}: {tid}")
        if tree_proofs.TARGETS[tid]["root"] != root:
            raise ValueError(f"Target {tid} does not belong to root {root}")
        if type(spec) is not dict:
            raise ValueError(f"Invalid target entry for {tid}")
        if spec.get("basis") != tree_proofs.target_basis(tid):
            raise ValueError(f"Target basis mismatch for {tid} in package {slug}")
        term = spec.get("term")
        if type(term) is not str or not TERM_RE.fullmatch(term):
            raise ValueError(f"Invalid Lean term name for {tid}: {term}")
        axioms = spec.get("axioms")
        if (
            type(axioms) is not list
            or not all(type(a) is str for a in axioms)
            or len(set(axioms)) != len(axioms)
            or not set(axioms) <= tree_proofs.STANDARD
        ):
            raise ValueError(f"Invalid axioms list for {tid}: {axioms}")
    return manifest, modules, levels, src_root


def validate_package(pkg_dir, expected_slug=None):
    """Validate a proof package directory and return its parsed manifest."""
    manifest, _, _, _ = _inspect_package(pkg_dir, expected_slug=expected_slug)
    return manifest


def _load_slugs(registry_path=REGISTRY_FILE):
    if not Path(registry_path).is_file():
        return []
    slugs = json.loads(Path(registry_path).read_bytes().decode("utf-8"), object_pairs_hook=read_object)
    if type(slugs) is not list or not all(type(s) is str and SLUG_RE.fullmatch(s) for s in slugs):
        raise ValueError("Expected list of valid package slugs in tree-packages.json")
    if len(set(slugs)) != len(slugs):
        raise ValueError("Duplicate package slug in tree-packages.json")
    return slugs


def load_packages(registry_path=REGISTRY_FILE, proofs_dir=PROOFS_DIR):
    """Load and validate all registered multi-module proof packages."""
    slugs = _load_slugs(registry_path)
    out = {}
    proofs_dir = Path(proofs_dir)
    for slug in slugs:
        pkg_dir = proofs_dir / slug
        manifest = validate_package(pkg_dir, expected_slug=slug)
        pkg_rel = f"formal/proofs/{slug}"
        try:
            rel_from_root = pkg_dir.resolve().relative_to(ROOT.resolve())
            pkg_rel = rel_from_root.as_posix()
        except ValueError:
            pass
        for tid, spec in manifest["targets"].items():
            if tid in out:
                raise ValueError(f"Target {tid} claimed by multiple packages: {out[tid]['package']} and {slug}")
            out[tid] = dict(
                task=tree_proofs.PROJECT,
                id=tid,
                issue=None,
                pr=manifest.get("pr"),
                ci_run=manifest.get("ci_run"),
                owner_id=manifest["owner_id"],
                user=manifest["user"],
                agent=manifest.get("agent"),
                digest=manifest["tree_sha256"][:20],
                basis=spec["basis"],
                axioms=sorted(spec["axioms"]),
                points=tree_proofs.POINTS[tid],
                status="verified",
                archived=True,
                verification="multi_module_package",
                package=slug,
                package_path=pkg_rel,
                entry_module=manifest["entry_module"],
                term=spec["term"],
                module_count=manifest["module_count"],
                tree_sha256=manifest["tree_sha256"],
            )
    return out


def root_opens(root, module=None):
    if root == "CD-004":
        return "open Real Filter\nopen scoped Topology\nopen LCD004_RFChainGap RT4"
    if root == tree_proofs.milac_spec.CASE:
        return "open MeasureTheory\nopen scoped Matrix Classical\nopen LCD008_MiLACRigidity RT8"
    if root == tree_proofs.isac_spec.CASE:
        return (
            "open Filter MeasureTheory ProbabilityTheory\n"
            "open scoped NNReal ENNReal ComplexConjugate Topology\n"
            "open LCD009_ISACReferenceBits RT9"
        )
    if root == tree_proofs.air_spec.CASE:
        return (
            "open Filter MeasureTheory\n"
            "open scoped ComplexConjugate Matrix Topology\n"
            "open LCD010_AirCalibration RT10"
        )
    if module == Path(tree_proofs.cd005_l4_spec.SOURCE).stem:
        return "open Real Filter MeasureTheory\nopen scoped Topology\nopen LCD005_SamplingPhaseTransition RT5 RT5L4"
    return "open Real Filter MeasureTheory\nopen scoped Topology\nopen LCD005_SamplingPhaseTransition RT5"


def _safe_ident(tid):
    return "verified_" + re.sub(r"[^A-Za-z0-9]", "_", tid)


def audit_source(manifest):
    """Generate a read-only Lean audit module verifying every target in the package."""
    root = manifest["root"]
    target_mods = list(dict.fromkeys(
        Path(tree_proofs.target_source(tid)).stem for tid in manifest["targets"]
    ))
    imports = "\n".join(f"import {m}" for m in [*target_mods, manifest["entry_module"]])
    opens = root_opens(
        root,
        Path(tree_proofs.cd005_l4_spec.SOURCE).stem
        if Path(tree_proofs.cd005_l4_spec.SOURCE).stem in target_mods
        else None,
    )
    decls = []
    checks = []
    for tid, spec in manifest["targets"].items():
        goal = tree_proofs.TARGETS[tid]["goal"]
        name = _safe_ident(tid)
        term = spec["term"]
        decls.append(f"theorem {name} : {goal} :=\n  (_root_.{term} : {goal})")
        checks.append(f"#check (SNR_PackageAudit.{name} : {goal})")
        checks.append(f"#print axioms SNR_PackageAudit.{name}")
    body = "\n\n".join(decls)
    footer = "\n".join(checks)
    return f"""{imports}

noncomputable section
{opens}

namespace SNR_PackageAudit

{body}

end SNR_PackageAudit

{footer}
"""


def proof_stub(tid, win):
    """Generate the published tree/proofs/<tid>.lean audit stub for a package-verified target."""
    row = tree_proofs.TARGETS[tid]
    mod = Path(tree_proofs.target_source(tid)).stem
    opens = root_opens(row["root"], mod)
    goal = row["goal"]
    provenance = f"PR #{win['pr']}" if win.get("pr") is not None else f"package {win['package']}"
    ci_note = f"\n-- CI verification run: {win['ci_run']}" if win.get("ci_run") else ""
    return f"""-- SNR Quest · Verified Multi-Module Lean 4 Package Proof
-- Target: {tid} ({row['decl']})
-- Package: {win['package']} ({win['package_path']}, {win['module_count']} modules)
-- Tree SHA-256: {win['tree_sha256']}
-- Author: @{win['user']} (GitHub ID {win['owner_id']}) · {provenance}{ci_note}
import {mod}
import {win['entry_module']}

noncomputable section
{opens}

namespace SNR_PackageAudit
theorem verified_goal : {goal} :=
  (_root_.{win['term']} : {goal})
end SNR_PackageAudit

#check (SNR_PackageAudit.verified_goal : {goal})
#print axioms SNR_PackageAudit.verified_goal
"""


def _resolve_compiler():
    home = os.environ.get("SNR_LEAN_HOME")
    if home:
        exe = Path(home, "bin", "lean.exe" if os.name == "nt" else "lean")
        if exe.is_file():
            return [str(exe)]
    return mw_check.compiler()


def _resolve_mathlib_home():
    if os.environ.get("SNR_MATHLIB_HOME"):
        return Path(os.environ["SNR_MATHLIB_HOME"]).resolve()
    default = (Path(tempfile.gettempdir()) / "snr-mathlib-4.36.0").resolve()
    if (default / "lean_path.txt").is_file() or (default / "mathlib" / ".lake" / "build" / "lib" / "lean").is_dir():
        return default
    raise ValueError("Set SNR_MATHLIB_HOME or run: bash formal/mathlib_env.sh")


def _base_mathlib_paths(mathlib_home):
    """Return existing Mathlib olean directories (excluding cached SNR official objects)."""
    path_file = mathlib_home / "lean_path.txt"
    if path_file.is_file():
        raw = path_file.read_text(encoding="utf-8").strip()
        sep = ":" if ":" in raw else os.pathsep
        entries = [p.strip() for p in raw.split(sep) if p.strip()]
        paths = []
        for rel in entries:
            if rel == "objects" or rel.startswith("objects/") or rel.startswith("objects\\"):
                continue
            full = mathlib_home / rel
            if full.is_dir():
                paths.append(str(full))
        if paths:
            return paths
    if os.getenv("GITHUB_ACTIONS") == "true":
        raise RuntimeError(f"Missing valid lean_path.txt in {mathlib_home}")
    mathlib_root = mathlib_home / "mathlib"
    candidates = [mathlib_root / ".lake" / "build" / "lib" / "lean"]
    pkg_root = mathlib_root / ".lake" / "packages"
    if pkg_root.is_dir():
        for pkg in sorted(pkg_root.iterdir()):
            lib_dir = pkg / ".lake" / "build" / "lib" / "lean"
            if lib_dir.is_dir():
                candidates.append(lib_dir)
    found = [str(p) for p in candidates if p.is_dir()]
    if not found:
        raise ValueError(f"Missing Mathlib .olean directories under {mathlib_home}")
    return found


def _collect_mathlib_imports(modules):
    mods = set()
    for path in modules.values():
        for imp in extract_imports(path.read_text(encoding="utf-8")):
            if imp == "Mathlib" or imp.startswith("Mathlib."):
                mods.add(imp)
    return sorted(mods)


def _ensure_mathlib_imports(mathlib_home, modules):
    needed = _collect_mathlib_imports(modules)
    if not needed:
        return
    mathlib_dir = mathlib_home / "mathlib"
    lib_dir = mathlib_dir / ".lake" / "build" / "lib" / "lean"
    if not lib_dir.is_dir():
        return
    missing = [m for m in needed if not (lib_dir / (m.replace(".", "/") + ".olean")).is_file()]
    if not missing:
        return
    lake_dir = os.environ.get("SNR_LEAN_HOME")
    lake_exe = "lake"
    if lake_dir:
        cand = Path(lake_dir, "bin", "lake.exe" if os.name == "nt" else "lake")
        if cand.is_file():
            lake_exe = str(cand)
    elif os.name == "nt":
        default_lake = Path(os.getenv("ELAN_HOME", Path.home() / ".elan")) / "toolchains" / f"leanprover--lean4---v{LEAN_VERSION}" / "bin" / "lake.exe"
        if default_lake.is_file():
            lake_exe = str(default_lake)
    if not ((mathlib_dir / "lakefile.lean").is_file() or (mathlib_dir / "lakefile.toml").is_file()):
        raise RuntimeError(
            "Missing Mathlib .olean files and no lakefile in mathlib dir: " + ", ".join(missing[:10])
        )
    args = [lake_exe, "exe", "cache", "get"] if "Mathlib" in missing else [lake_exe, "exe", "cache", "get", *missing]
    subprocess.run(args, cwd=mathlib_dir, check=True)


def _run_lean_file(cmd, env, cwd, timeout):
    proc = subprocess.run(
        cmd,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        cwd=cwd,
        env=env,
        timeout=timeout,
    )
    output = proc.stdout.decode("utf-8", "replace")
    return proc.returncode, output


def _compile_module(compiler, memory, objects_dir, src_file, mod_name, env, cwd, timeout):
    olean = objects_dir / (mod_name.replace(".", "/") + ".olean")
    olean.parent.mkdir(parents=True, exist_ok=True)
    rel_src = src_file.relative_to(cwd)
    cmd = [*compiler, "-j1", f"-M{memory}", "-T2000000", "-o", str(olean), str(rel_src)]
    rc, output = _run_lean_file(cmd, env, cwd, timeout)
    if rc != 0 or "warning:" in output or "sorryAx" in output:
        raise RuntimeError(f"Lean compilation failed for {mod_name} (rc={rc}):\n{output[:3000]}")
    return mod_name


def verify_package(pkg_dir, *, jobs=2, memory=5120, module_timeout=600, update_axioms=False):
    """Compile official root sources and all package modules from scratch in Lean 4.36.0 + Mathlib."""
    t0 = time.monotonic()
    manifest, modules, levels, _ = _inspect_package(pkg_dir)
    compiler = _resolve_compiler()
    mathlib_home = _resolve_mathlib_home()
    official_modules = {
        (ROOT / rel).stem: ROOT / rel
        for rel in tree_proofs.proof_sources(manifest["root"])
    }
    official_levels = topo_sort_modules(official_modules)
    _ensure_mathlib_imports(mathlib_home, {**official_modules, **modules})
    mathlib_paths = _base_mathlib_paths(mathlib_home)

    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src_stage = work / "src"
        src_stage.mkdir()
        obj_dir = work / "objects"
        obj_dir.mkdir()
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([str(obj_dir), *mathlib_paths])

        for level in official_levels:
            for mod_name in level:
                staged = src_stage / (mod_name + ".lean")
                shutil.copyfile(official_modules[mod_name], staged)
                _compile_module(compiler, memory, obj_dir, staged, mod_name, env, src_stage, module_timeout)

        staged_modules = {}
        for mod_name, orig_path in modules.items():
            staged = src_stage / (mod_name.replace(".", "/") + ".lean")
            staged.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(orig_path, staged)
            staged_modules[mod_name] = staged

        for level in levels:
            if jobs <= 1 or len(level) == 1:
                for mod_name in level:
                    _compile_module(
                        compiler, memory, obj_dir, staged_modules[mod_name], mod_name, env, src_stage, module_timeout
                    )
            else:
                with ThreadPoolExecutor(max_workers=min(jobs, len(level))) as pool:
                    futures = [
                        pool.submit(
                            _compile_module,
                            compiler, memory, obj_dir, staged_modules[m], m, env, src_stage, module_timeout,
                        )
                        for m in level
                    ]
                    for fut in futures:
                        fut.result()

        audit_file = src_stage / "SNR_PackageAudit_Entry.lean"
        audit_file.write_text(audit_source(manifest), encoding="utf-8", newline="\n")
        rc, output = _run_lean_file(
            [*compiler, "-j1", f"-M{memory}", "-T2000000", str(audit_file.relative_to(src_stage))],
            env,
            src_stage,
            module_timeout,
        )
        if rc != 0 or "warning:" in output or "sorryAx" in output:
            raise RuntimeError(f"Package audit failed (rc={rc}):\n{output[:3000]}")

    verified_targets = {}
    for tid, spec in manifest["targets"].items():
        decl_name = f"SNR_PackageAudit.{_safe_ident(tid)}"
        deps = mw_check.axiom_report(output, decl_name)
        if deps is None:
            raise RuntimeError(f"Missing or non-standard axiom report for {tid} ({decl_name}):\n{output[:2000]}")
        if not update_axioms and sorted(deps) != sorted(spec["axioms"]):
            raise RuntimeError(f"Axioms changed for {tid}: expected {spec['axioms']}, got {deps}")
        verified_targets[tid] = deps

    return dict(
        status="verified",
        package=manifest["package"],
        module_count=manifest["module_count"],
        tree_sha256=manifest["tree_sha256"],
        elapsed_s=round(time.monotonic() - t0, 2),
        targets=verified_targets,
    )


def init_manifest(
    pkg_dir,
    *,
    package=None,
    root,
    entry_module,
    owner_id,
    user,
    targets,
    src_dir="src",
    agent=None,
    pr=None,
    ci_run=None,
    verify_now=False,
):
    """Create a validated manifest.json for a proof package directory."""
    pkg_dir = Path(pkg_dir)
    slug = package or pkg_dir.name
    src_root = _resolve_src_dir(pkg_dir, src_dir)
    modules = discover_modules(src_root)
    if not modules:
        raise ValueError(f"No .lean modules found under {src_root}")
    target_map = {}
    for tid, term in targets.items():
        if tid not in tree_proofs.TARGETS:
            raise ValueError(f"Unknown Research Tree target: {tid}")
        target_map[tid] = {
            "basis": tree_proofs.target_basis(tid),
            "term": term,
            "axioms": sorted(tree_proofs.STANDARD),
        }
    manifest = {
        "schema": SCHEMA,
        "package": slug,
        "root": root,
        "lean": LEAN_VERSION,
        "mathlib": MATHLIB_TAG,
        "mathlib_commit": MATHLIB_COMMIT,
        "src_dir": src_dir,
        "entry_module": entry_module,
        "module_count": len(modules),
        "tree_sha256": compute_tree_sha256(src_root),
        "owner_id": owner_id,
        "user": user,
        "agent": agent,
        "pr": pr,
        "ci_run": ci_run,
        "targets": target_map,
    }
    manifest_path = pkg_dir / "manifest.json"
    manifest_path.write_text(
        json.dumps(manifest, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    validate_package(pkg_dir, expected_slug=slug)
    if verify_now:
        res = verify_package(pkg_dir, update_axioms=True)
        for tid, deps in res["targets"].items():
            manifest["targets"][tid]["axioms"] = sorted(deps)
        manifest_path.write_text(
            json.dumps(manifest, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
            newline="\n",
        )
        validate_package(pkg_dir, expected_slug=slug)
    return manifest


def smoke_check():
    """End-to-end positive and negative multi-module Lean verification test."""
    arch = tree_proofs.load_archive()
    x_join_body = arch["CD-005-X-JOIN"]["proof"]
    indented_body = "\n".join("  " + line if line else "" for line in x_join_body.splitlines())

    with tempfile.TemporaryDirectory() as tmp:
        pkg = Path(tmp) / "smoke-cd005"
        src = pkg / "src" / "SmokePkg"
        src.mkdir(parents=True)
        (src / "Helper.lean").write_text(
            f"""import ResearchTree

noncomputable section
open Real Filter MeasureTheory
open scoped Topology
open LCD005_SamplingPhaseTransition RT5

namespace SmokePkg
theorem x_join_helper : RT5.LocalizeJoin := by
{indented_body}
end SmokePkg
""",
            encoding="utf-8",
            newline="\n",
        )
        (src / "Entry.lean").write_text(
            """import SmokePkg.Helper

namespace SmokePkg
theorem x_join_entry : RT5.LocalizeJoin := x_join_helper
end SmokePkg
""",
            encoding="utf-8",
            newline="\n",
        )
        manifest = init_manifest(
            pkg,
            package="smoke-cd005",
            root="CD-005",
            entry_module="SmokePkg.Entry",
            owner_id=85719815,
            user="wjc1207",
            targets={"CD-005-X-JOIN": "SmokePkg.x_join_entry"},
        )
        res = verify_package(pkg, jobs=2, memory=2048, module_timeout=180)
        if res["status"] != "verified" or not set(res["targets"]["CD-005-X-JOIN"]) <= tree_proofs.STANDARD:
            raise RuntimeError(f"Smoke positive control failed: {res}")

        # Negative control 1: tampered source file breaks tree_sha256.
        helper_orig = (src / "Helper.lean").read_text(encoding="utf-8")
        (src / "Helper.lean").write_text(helper_orig + "\n-- tampered\n", encoding="utf-8", newline="\n")
        try:
            validate_package(pkg)
            raise RuntimeError("Negative control 1 failed: tampered tree_sha256 was accepted")
        except ValueError:
            pass

        # Negative control 2: forbidden axiom/sorry token inside code.
        (src / "Entry.lean").write_text(
            "import SmokePkg.Helper\naxiom cheat : False\n",
            encoding="utf-8",
            newline="\n",
        )
        try:
            manifest["tree_sha256"] = compute_tree_sha256(pkg / "src")
            (pkg / "manifest.json").write_text(json.dumps(manifest), encoding="utf-8", newline="\n")
            validate_package(pkg)
            raise RuntimeError("Negative control 2 failed: forbidden axiom token was accepted")
        except ValueError:
            pass

        # Negative control 3: wrong Lean term type rejected by kernel audit.
        (src / "Entry.lean").write_text(
            "import SmokePkg.Helper\nnamespace SmokePkg\ntheorem wrong_goal : True := trivial\nend SmokePkg\n",
            encoding="utf-8",
            newline="\n",
        )
        manifest["targets"]["CD-005-X-JOIN"]["term"] = "SmokePkg.wrong_goal"
        manifest["tree_sha256"] = compute_tree_sha256(pkg / "src")
        (pkg / "manifest.json").write_text(json.dumps(manifest), encoding="utf-8", newline="\n")
        try:
            verify_package(pkg, jobs=2, memory=2048, module_timeout=180)
            raise RuntimeError("Negative control 3 failed: wrong Lean goal type was accepted")
        except RuntimeError:
            pass

    return res


def _parse_target_args(items):
    targets = {}
    for item in items:
        if "=" not in item:
            raise ValueError(f"Expected TARGET_ID=TERM, got: {item}")
        tid, term = item.split("=", 1)
        if tid in targets:
            raise ValueError(f"Duplicate target argument: {tid}")
        targets[tid] = term
    return targets


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    cmds = parser.add_subparsers(dest="action", required=True)

    p_init = cmds.add_parser("init", help="Generate manifest.json for a proof package directory")
    p_init.add_argument("pkg_dir", type=Path)
    p_init.add_argument("--package", default=None)
    p_init.add_argument("--root", required=True, choices=sorted(ROOTS))
    p_init.add_argument("--entry", required=True)
    p_init.add_argument("--owner-id", type=int, required=True)
    p_init.add_argument("--user", required=True)
    p_init.add_argument("--agent", type=int, default=None)
    p_init.add_argument("--pr", type=int, default=None)
    p_init.add_argument("--ci-run", default=None)
    p_init.add_argument("--src-dir", default="src")
    p_init.add_argument("--target", action="append", required=True, metavar="TID=TERM")
    p_init.add_argument("--verify-axioms", action="store_true")

    p_val = cmds.add_parser("validate", help="Validate one package or all registered packages")
    p_val.add_argument("pkg_dir", type=Path, nargs="?")

    p_chk = cmds.add_parser("check", help="Compile and audit a proof package in Lean 4.36.0 + Mathlib")
    p_chk.add_argument("pkg_dir", type=Path)
    p_chk.add_argument("--jobs", type=int, default=2)
    p_chk.add_argument("--memory", type=int, default=5120)
    p_chk.add_argument("--timeout", type=int, default=600)

    cmds.add_parser("ci", help="Verify all registered packages in Lean (or run smoke test when empty)")

    args = parser.parse_args()
    if args.action == "init":
        manifest = init_manifest(
            args.pkg_dir,
            package=args.package,
            root=args.root,
            entry_module=args.entry,
            owner_id=args.owner_id,
            user=args.user,
            targets=_parse_target_args(args.target),
            src_dir=args.src_dir,
            agent=args.agent,
            pr=args.pr,
            ci_run=args.ci_run,
            verify_now=args.verify_axioms,
        )
        print(json.dumps({
            "status": "initialized",
            "package": manifest["package"],
            "module_count": manifest["module_count"],
            "tree_sha256": manifest["tree_sha256"],
            "targets": list(manifest["targets"]),
        }, ensure_ascii=False, indent=2))
    elif args.action == "validate":
        if args.pkg_dir is not None:
            manifest = validate_package(args.pkg_dir)
            print(f"Validated package {manifest['package']} ({manifest['module_count']} modules, {len(manifest['targets'])} targets).")
        else:
            winners = load_packages()
            slugs = _load_slugs()
            print(f"Validated {len(slugs)} registered proof packages ({len(winners)} targets).")
    elif args.action == "check":
        res = verify_package(args.pkg_dir, jobs=args.jobs, memory=args.memory, module_timeout=args.timeout)
        print(json.dumps(res, ensure_ascii=False, indent=2))
    elif args.action == "ci":
        slugs = _load_slugs()
        load_packages()
        if not slugs:
            res = smoke_check()
            print(f"No registered multi-module packages; Lean 4.36.0 smoke & negative controls passed in {res['elapsed_s']}s.")
            return
        results = []
        for slug in slugs:
            res = verify_package(PROOFS_DIR / slug)
            results.append(res)
        print(json.dumps(results, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RuntimeError, subprocess.SubprocessError) as exc:
        raise SystemExit(str(exc)) from None

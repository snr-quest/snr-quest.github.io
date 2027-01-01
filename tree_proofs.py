"""Sandboxed Lean 4.36.0 + Mathlib proof verification for Research Tree targets."""
import argparse
import base64
import binascii
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
import zlib

sys.path.insert(0, str(Path(__file__).resolve().parent))
import activity
from score import read_object
from tree_spec import EXTRA_TREE_SOURCES, NODES, SPLITS, TARGET_SOURCES, TREE_SOURCES
import milac_spec
import isac_spec
import air_spec
import cd005_l4_spec

ROOT = Path(__file__).resolve().parent
ARCHIVE_FILE = ROOT / "tree-archive.json"
PROJECT = "tree-v1"
PREFIX = "SNR Tree | "
MAX_BYTES = 160000
MAX_BODY_BYTES = 64000
MAX_LINES = 4000
MAX_LINE_LEN = 600
MAX_USER_FAILURES = 2
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
EXTRA_IMPORTS = (
    "Mathlib.Tactic.Linarith",
    "Mathlib.Tactic.Positivity",
    "Mathlib.Tactic.Ring",
    "Mathlib.Tactic.FieldSimp",
    "Mathlib.Tactic.GCongr",
)
CD005_IMPORTS = (
    "Mathlib.RingTheory.Polynomial.Chebyshev",
    "Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic",
    "Mathlib.LinearAlgebra.Lagrange",
    "Mathlib.Analysis.SpecialFunctions.Bernstein",
    "Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse",
    "Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv",
    "Mathlib.Analysis.SpecialFunctions.Trigonometric.Series",
    "Mathlib.Analysis.Calculus.Taylor",
    "Mathlib.Analysis.Complex.CauchyIntegral",
    "Mathlib.Analysis.Complex.TaylorSeries",
    "Mathlib.Analysis.Analytic.RadiusLiminf",
    "Mathlib.Analysis.Analytic.Uniqueness",
    "Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus",
    "Mathlib.Analysis.Fourier.AddCircle",
)


def extra_imports(root):
    return (*EXTRA_IMPORTS, *CD005_IMPORTS) if root == "CD-005" else EXTRA_IMPORTS
FORBIDDEN = frozenset({
    "sorry", "admit", "axiom", "unsafe", "opaque", "partial", "extern",
    "implemented_by", "run_cmd", "run_tac", "elab", "macro", "syntax",
    "declare_syntax_cat", "initialize", "builtin_initialize", "import",
    "set_option", "attribute", "namespace", "section", "end",
    "theorem", "lemma", "def", "structure", "inductive", "class",
    "instance", "native_decide", "local", "scoped", "open", "universe",
    "variable", "export", "mutual", "deriving", "macro_rules",
    "elab_rules", "notation", "prefix", "infix", "infixl", "infixr",
    "postfix", "Lean", "IO", "System",
})
TOKEN = re.compile(r"#?[A-Za-z_][A-Za-z0-9_']*")

NODE_POINTS = {
    **milac_spec.POINTS,
    **isac_spec.POINTS,
    **air_spec.POINTS,
    **cd005_l4_spec.POINTS,
    "CD-004": 500,
    "CD-004-U": 200,
    "CD-004-L": 200,
    "CD-004-U0": 150,
    "CD-004-UD": 150,
    "CD-004-L0": 150,
    "CD-004-LD": 150,
    "CD-005": 500,
    "CD-005-S": 200,
    "CD-005-X": 200,
    "CD-005-B": 200,
    "CD-005-SL": 150,
    "CD-005-SR": 150,
    "CD-005-XL": 150,
    "CD-005-XH": 150,
}

JOIN_POINTS = {
    **milac_spec.JOIN_POINTS,
    **isac_spec.JOIN_POINTS,
    **air_spec.JOIN_POINTS,
    **cd005_l4_spec.JOIN_POINTS,
    "CD-004-JOIN": 100,
    "CD-004-U-JOIN": 80,
    "CD-004-L-JOIN": 80,
    "CD-005-JOIN": 100,
    "CD-005-S-JOIN": 80,
    "CD-005-X-JOIN": 80,
}


def join_id(parent_id):
    return f"{parent_id}-JOIN"


def _build_targets():
    targets = {}
    node_map = {n["id"]: n for n in NODES}
    for n in NODES:
        key = n["id"]
        root = key[:6]
        decl = n["target"]
        existential = root == "CD-005" and key != "CD-005" and key not in cd005_l4_spec.CLOSED
        goal = f"∃ t : RT5.Candidate, RT5.valid t ∧ {decl} t" if existential else decl
        targets[key] = dict(
            id=key,
            root=root,
            node=key,
            kind="node",
            decl=decl,
            goal=goal,
            existential=existential,
            points=NODE_POINTS[key],
            title=tuple(n["title"]),
        )
        if key == "CD-005":
            targets["CD-005-JOINT"] = dict(
                id="CD-005-JOINT",
                root="CD-005",
                node="CD-005",
                kind="joint",
                decl="RT5.Joint",
                goal="RT5.Joint",
                existential=False,
                points=400,
                title=("CD-005 共享见证联合命题", "CD-005 shared-witness joint obligation"),
            )
    for s in SPLITS:
        parent = s["parent"]
        root = parent[:6]
        jid = join_id(parent)
        decl = s["join"]
        ptitle = node_map[parent]["title"]
        targets[jid] = dict(
            id=jid,
            root=root,
            node=parent,
            kind="join",
            decl=decl,
            goal=decl,
            existential=False,
            points=JOIN_POINTS[jid],
            title=(f"{parent} 组合条件 · {ptitle[0]}", f"{parent} assembly · {ptitle[1]}"),
        )
    return targets


TARGETS = _build_targets()
POINTS = {k: v["points"] for k, v in TARGETS.items()}


def _source_text(relpath):
    return (ROOT / relpath).read_text(encoding="utf-8").rstrip() + "\n"


def target_source(key):
    return TARGET_SOURCES.get(key, TREE_SOURCES[TARGETS[key]["root"]])


def target_sources(key):
    """Exact import closure per target. Do not perturb historical L1-L3 digests."""
    src = target_source(key)
    root = TARGETS[key]["root"]
    if src == cd005_l4_spec.SOURCE:
        return (src, TREE_SOURCES[root], "formal/ChainGap.lean", "formal/BitBudget.lean")
    return proof_sources(root) if root != "CD-005" else (TREE_SOURCES[root], "formal/ChainGap.lean", "formal/BitBudget.lean")


@lru_cache(maxsize=None)
def target_basis(key):
    if key not in TARGETS:
        raise ValueError("Unknown Research Tree target")
    row = TARGETS[key]
    data = [key, row["goal"], *(_source_text(p) for p in target_sources(key))]
    raw = json.dumps(data, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(raw.encode("utf-8")).hexdigest()


def proof_sources(root):
    """Ordered import closure. Do not rehash historical goals when adding another tree."""
    originals = {
        milac_spec.CASE: ("formal/MiLAC.lean",),
        isac_spec.CASE: ("formal/ISAC.lean",),
        air_spec.CASE: ("formal/AirCalibration.lean",),
    }.get(root, ("formal/ChainGap.lean", "formal/BitBudget.lean"))
    return (TREE_SOURCES[root], *EXTRA_TREE_SOURCES.get(root, ()), *originals)


def clean(proof):
    """Reject commands, comments, strings, sorry/axioms and oversized proofs."""
    if type(proof) is not str or not 0 < len(proof.encode("utf-8")) <= MAX_BYTES:
        raise ValueError(f"Expected a proof body of 1 to {MAX_BYTES} UTF-8 bytes")
    proof = proof.replace("\r\n", "\n").strip("\n").rstrip(" \n")
    lines = proof.split("\n")
    if not proof or lines[0].startswith(" ") or len(lines) > MAX_LINES:
        raise ValueError(f"Start at column one and use at most {MAX_LINES} lines")
    if any((ord(c) < 32 and c != "\n") or ord(c) == 127 for c in proof):
        raise ValueError("Control characters are not permitted")
    if '"' in proof or "--" in proof or "/-" in proof or "-/" in proof:
        raise ValueError("Comments and string literals are not permitted")
    for n, line in enumerate(lines, 1):
        if len(line) > MAX_LINE_LEN:
            raise ValueError(f"Line {n}: exceeds {MAX_LINE_LEN} characters")
        for token in TOKEN.findall(line):
            if token.startswith("#") or token in FORBIDDEN:
                raise ValueError(f"Line {n}: forbidden token in proof body: {token}")
    return proof


def _record(key, obj):
    body = json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    if len(body.encode("utf-8")) > MAX_BODY_BYTES:
        raise ValueError(f"Encoded proof record exceeds {MAX_BODY_BYTES} UTF-8 bytes")
    digest = hashlib.sha256(body.encode("utf-8")).hexdigest()[:20]
    return dict(title=f"{PREFIX}{PROJECT} | {key} | {digest}", body=body)


def _decode_zlib(b64):
    if type(b64) is not str or not 0 < len(b64) <= MAX_BODY_BYTES:
        raise ValueError("Invalid compressed proof payload")
    try:
        compressed = base64.b64decode(b64.encode("ascii"), validate=True)
        dobj = zlib.decompressobj()
        raw = dobj.decompress(compressed, MAX_BYTES + 1)
    except (UnicodeEncodeError, binascii.Error, zlib.error) as exc:
        raise ValueError("Malformed compressed proof payload") from exc
    if len(raw) > MAX_BYTES or dobj.unconsumed_tail or not dobj.eof:
        raise ValueError(f"Expected a proof body of 1 to {MAX_BYTES} UTF-8 bytes")
    try:
        tail = dobj.flush()
        if len(raw) + len(tail) > MAX_BYTES:
            raise ValueError(f"Expected a proof body of 1 to {MAX_BYTES} UTF-8 bytes")
        return (raw + tail).decode("utf-8")
    except (zlib.error, UnicodeDecodeError) as exc:
        raise ValueError("Compressed proof is not valid UTF-8") from exc


def payload(key, proof, basis=None):
    if type(key) is not str or key not in TARGETS:
        raise ValueError("Unknown Research Tree target")
    if basis is None:
        basis = target_basis(key)
    if type(basis) is not str or not re.fullmatch(r"[0-9a-f]{64}", basis):
        raise ValueError("Expected 64-char hex basis digest")
    cleaned = clean(proof)
    obj = {"basis": basis, "id": key, "project": PROJECT, "proof": cleaned}
    body = json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    if len(body.encode("utf-8")) > MAX_BODY_BYTES:
        b64 = base64.b64encode(zlib.compress(cleaned.encode("utf-8"), 9)).decode("ascii")
        obj = {"basis": basis, "id": key, "project": PROJECT, "proof_zlib": b64}
    return _record(key, obj)


def parse(item):
    raw = item.get("body")
    if type(raw) is not str or len(raw.encode("utf-8")) > MAX_BODY_BYTES:
        raise ValueError("Invalid record size")
    data = json.loads(raw, object_pairs_hook=read_object)
    if type(data) is not dict or data.get("project") != PROJECT or data.get("id") not in TARGETS:
        raise ValueError("Unknown project or target")
    key, basis = data["id"], data.get("basis")
    if type(basis) is not str or not re.fullmatch(r"[0-9a-f]{64}", basis):
        raise ValueError("Expected 64-char hex basis digest")
    if set(data) == {"basis", "id", "project", "proof"}:
        proof = clean(data["proof"])
        rec_obj = {"basis": basis, "id": key, "project": PROJECT, "proof": proof}
    elif set(data) == {"basis", "id", "project", "proof_zlib"}:
        b64 = data["proof_zlib"]
        proof = clean(_decode_zlib(b64))
        rec_obj = {"basis": basis, "id": key, "project": PROJECT, "proof_zlib": b64}
    else:
        raise ValueError("Invalid Research Tree proof record")
    if item.get("title") != _record(key, rec_obj)["title"]:
        raise ValueError("Fingerprint mismatch")
    return key, basis, proof


def source(key, proof):
    """Wrap the tactic body in a closed target theorem importing compiled Mathlib & ResearchTree."""
    row = TARGETS[key]
    module = Path(target_source(key)).stem
    imports = "\n".join(f"import {mod}" for mod in (module, *extra_imports(row["root"])))
    if row["root"] == "CD-004":
        opens = "open Real Filter\nopen scoped Topology\nopen LCD004_RFChainGap RT4"
    elif row["root"] == milac_spec.CASE:
        opens = "open MeasureTheory\nopen scoped Matrix Classical\nopen LCD008_MiLACRigidity RT8"
    elif row["root"] == isac_spec.CASE:
        opens = ("open Filter MeasureTheory ProbabilityTheory\n"
                 "open scoped NNReal ENNReal ComplexConjugate Topology\n"
                 "open LCD009_ISACReferenceBits RT9")
    elif row["root"] == air_spec.CASE:
        opens = ("open Filter MeasureTheory\nopen scoped ComplexConjugate Matrix Topology\n"
                 "open LCD010_AirCalibration RT10")
    elif module == Path(cd005_l4_spec.SOURCE).stem:
        opens = "open Real Filter MeasureTheory\nopen scoped Topology\nopen LCD005_SamplingPhaseTransition RT5 RT5L4"
    else:
        opens = "open Real Filter MeasureTheory\nopen scoped Topology\nopen LCD005_SamplingPhaseTransition RT5"
    body = "\n".join("  " + line if line else "" for line in proof.splitlines())
    goal = row["goal"]
    return f"""{imports}

noncomputable section
{opens}

namespace SNR_TreeProof
theorem verified_goal : {goal} := by
{body}
end SNR_TreeProof

#check (SNR_TreeProof.verified_goal : {goal})
#print axioms SNR_TreeProof.verified_goal
"""


def starter(key):
    row = TARGETS[key]
    cmd = f"python -I tree_proofs.py check {key} proof.txt"
    award = f"{POINTS[key]} Original pts on first verified proof" if POINTS[key] else "Practice · no points"
    notes = [
        f"-- SNR Quest · Research Tree · {key}",
        f"-- {row['title'][1]} ({award})",
        f"-- Goal: {row['goal']}",
    ]
    if row["existential"]:
        notes.append("-- Note: branch witnesses are independent here; shared-witness closure is CD-005-JOINT (RT5.Joint).")
    notes.extend([
        "-- Replace `skip` with your tactic proof. Put only the tactic body (starting at column 1) into proof.txt.",
        f"-- Local check:  {cmd}",
        f"-- Public submit: {cmd} --submit",
    ])
    return "\n".join(notes) + "\n" + source(key, "skip")


def _local_lean_path(mathlib_home):
    path_file = Path(mathlib_home) / "lean_path.txt"
    if not path_file.is_file():
        raise ValueError("Missing lean_path.txt in SNR_MATHLIB_HOME. Run: bash formal/mathlib_env.sh")
    entries = [p.strip() for p in path_file.read_text(encoding="utf-8").strip().split(":") if p.strip()]
    return os.pathsep.join(str(Path(mathlib_home) / rel) for rel in entries)


def run_lean(text, name="SNR_TreeProof.verified_goal", *, diagnostic=False):
    import mw_check
    if os.getenv("GITHUB_ACTIONS") == "true":
        home = os.environ.get("SNR_LEAN_HOME")
        mathlib = os.environ.get("SNR_MATHLIB_HOME")
        if not home or not Path(home, "bin", "lean").is_file():
            raise RuntimeError("Lean CI sandbox is not configured")
        if not mathlib or not Path(mathlib, "lean_path.txt").is_file():
            raise RuntimeError("Mathlib CI cache is not configured")
        rels = [p.strip() for p in Path(mathlib, "lean_path.txt").read_text(encoding="utf-8").strip().split(":") if p.strip()]
        container_path = ":".join(f"/mathlib/{rel}" for rel in rels)
        image = (ROOT / "formal" / "image.txt").read_text(encoding="utf-8").strip()
        command = [
            "docker", "run", "--rm", "--pull=never", "--network=none", "--read-only",
            "--user=65534:65534", "--cap-drop=ALL", "--security-opt=no-new-privileges",
            "--pids-limit=64", "--cpus=1", "--memory=6144m", "--memory-swap=6144m",
            "--mount", f"type=bind,src={home},dst=/lean,readonly",
            "--mount", f"type=bind,src={mathlib},dst=/mathlib,readonly",
            "-e", f"LEAN_PATH={container_path}",
            "-i", image, "/lean/bin/lean",
        ]
        env = None
    else:
        command = mw_check.compiler()
        env = os.environ.copy()
        if os.environ.get("SNR_TREE_LEAN_PATH"):
            env["LEAN_PATH"] = os.environ["SNR_TREE_LEAN_PATH"]
        elif os.environ.get("SNR_MATHLIB_HOME"):
            env["LEAN_PATH"] = _local_lean_path(os.environ["SNR_MATHLIB_HOME"])
        else:
            default_mathlib = Path(tempfile.gettempdir()) / "snr-mathlib-4.36.0"
            if (default_mathlib / "lean_path.txt").is_file():
                env["LEAN_PATH"] = _local_lean_path(default_mathlib)
            else:
                raise ValueError("Set SNR_MATHLIB_HOME or run: bash formal/mathlib_env.sh")
    full_cmd = command + ["--stdin", "-j1", "-M5120", "-T2000000"]
    with tempfile.TemporaryDirectory() as folder, tempfile.TemporaryFile() as log:
        try:
            proc = subprocess.run(full_cmd, input=text.encode("utf-8"), stdout=log, stderr=log,
                                  cwd=folder, env=env, timeout=240)
        except subprocess.TimeoutExpired:
            return dict(status="timeout")
        log.seek(0)
        output = log.read(65537).decode("utf-8", "replace")
    if proc.returncode in (125, 126, 127) and os.getenv("GITHUB_ACTIONS") == "true":
        raise RuntimeError("Lean container failed to start")
    dep = mw_check.axiom_report(output, name)
    if proc.returncode or len(output) > 65536 or dep is None or "warning:" in output or "sorryAx" in output:
        return dict(status="rejected", **({"diagnostic": output[:3000]} if diagnostic else {}))
    return dict(status="verified", axioms=dep)


def verify(key, proof, diagnostic=False):
    if key not in TARGETS:
        return dict(status="rejected", **({"diagnostic": "Unknown target"} if diagnostic else {}))
    try:
        cleaned = clean(proof)
    except ValueError as exc:
        return dict(status="rejected", **({"diagnostic": str(exc)} if diagnostic else {}))
    return run_lean(source(key, cleaned), diagnostic=diagnostic)


def load_archive(path=ARCHIVE_FILE):
    """Load and verify archived Research Tree proofs so CI skips re-checking historical winners."""
    from identity import valid_id
    if not path.is_file():
        return {}
    rows = json.loads(path.read_bytes())
    if type(rows) is not list:
        raise ValueError("Expected a list in tree-archive.json")
    out = {}
    for row in rows:
        if type(row) is not dict:
            raise ValueError("Invalid entry in tree-archive.json")
        key = row.get("id")
        if key not in TARGETS or key in out:
            raise ValueError(f"Unknown or duplicate archived target: {key}")
        basis = row.get("basis")
        if basis != target_basis(key):
            raise ValueError(f"Archived basis mismatch for {key}")
        proof = clean(row.get("proof"))
        expected_digest = payload(key, proof, basis)["title"].split()[-1]
        if row.get("digest") != expected_digest:
            raise ValueError(f"Archived digest mismatch for {key}")
        axioms = row.get("axioms")
        if type(axioms) is not list or not set(axioms) <= STANDARD:
            raise ValueError(f"Invalid archived axioms for {key}")
        if not valid_id(row.get("issue")) or not valid_id(row.get("owner_id")) or type(row.get("user")) is not str or not row["user"]:
            raise ValueError(f"Invalid archived author metadata for {key}")
        agent = row.get("agent")
        if agent is not None and not valid_id(agent):
            raise ValueError(f"Invalid archived agent ID for {key}")
        out[key] = dict(
            task=PROJECT, id=key, issue=row["issue"], owner_id=row["owner_id"],
            user=row["user"], agent=agent, digest=row["digest"], basis=basis,
            axioms=sorted(axioms), proof=proof, points=POINTS[key], status="verified", archived=True,
        )
    return out


def load_archived_winners(archive_path=ARCHIVE_FILE):
    """Merge archived Issue proofs and registered multi-module proof packages."""
    import tree_packages
    out = load_archive(archive_path)
    for tid, pkg_win in tree_packages.load_packages().items():
        if tid in out:
            raise ValueError(f"Duplicate archived proof target across Issue archive and packages: {tid}")
        out[tid] = pkg_win
    return out


def ledger(issues, enabled=False, archived=None):
    from identity import actor
    winners = ({k: dict(v) for k, v in archived.items()} if isinstance(archived, dict)
               else {r["id"]: dict(r) for r in (archived or ())})
    receipts = {str(w["issue"]): {k: v for k, v in w.items() if k not in ("proof", "archived")}
                for w in winners.values() if w.get("issue") is not None}
    user_failures = {}
    attempts = 0
    start = time.monotonic()
    for item in sorted(issues, key=lambda i: i["number"]):
        if not item.get("title", "").startswith(PREFIX):
            continue
        number = item["number"]
        try:
            uid, user = actor(item.get("user"))
            key, basis, proof = parse(item)
        except (ValueError, RecursionError, OverflowError):
            receipts[str(number)] = {"status": "invalid"}
            continue
        digest = item["title"].split()[-1]
        existing = winners.get(key)
        if existing and existing.get("archived") and existing.get("issue") == number and existing["digest"] == digest and existing["basis"] == basis:
            continue
        rec = receipts[str(number)] = {
            "status": "invalid", "task": PROJECT, "id": key, "owner_id": uid,
            "agent": item.get("agent"), "digest": digest, "basis": basis,
        }
        if basis != target_basis(key):
            rec.update(status="stale")
            continue
        if key in winners:
            dup = {"status": "duplicate"}
            if winners[key].get("issue") is not None:
                dup["first"] = winners[key]["issue"]
            if winners[key].get("package"):
                dup["package"] = winners[key]["package"]
            rec.update(dup)
            continue
        if not enabled:
            rec.update(status="pending")
            continue
        if user_failures.get(uid, 0) >= MAX_USER_FAILURES:
            rec.update(status="rate_limited", reason="user_failure_quota")
            continue
        if attempts >= 32 or time.monotonic() - start > 600:
            rec.update(status="deferred")
            continue
        attempts += 1
        result = verify(key, proof)
        rec.update(result)
        if result["status"] == "verified":
            winners[key] = dict(rec, issue=number, user=user, proof=proof, points=POINTS[key])
        else:
            user_failures[uid] = user_failures.get(uid, 0) + 1
    return winners, receipts


def need_lean(inbox, archived=None):
    if os.getenv("GITHUB_EVENT_NAME") != "issues":
        return True
    from identity import Registry
    if archived is None:
        archived = load_archived_winners()
    pages = json.loads(Path(inbox).read_bytes())
    reg = Registry(item for page in pages for item in page)
    for item in reg.submissions:
        if not item.get("title", "").startswith(PREFIX):
            continue
        try:
            key, basis, _ = parse(item)
        except (ValueError, RecursionError, OverflowError):
            continue
        if basis == target_basis(key) and key not in archived:
            return True
    return False


def ci_checks():
    """Verify every target goal typechecks as Prop in Mathlib and check positive/negative controls."""
    checks = []
    for tid, row in TARGETS.items():
        ident = "goal_" + re.sub(r"[^A-Za-z0-9]", "_", tid)
        checks.append(f"def {ident} : Prop := {row['goal']}\n#check ({ident} : Prop)")
    all_modules = list(dict.fromkeys([
        *(Path(src).stem for src in TREE_SOURCES.values()),
        *(Path(src).stem for seq in EXTRA_TREE_SOURCES.values() for src in seq),
    ]))
    decl_text = "\n".join([
        *(f"import {mod}" for mod in all_modules),
        *(f"import {mod}" for mod in (*EXTRA_IMPORTS, *CD005_IMPORTS)),
        "noncomputable section",
        "open Real Filter MeasureTheory",
        "open scoped Topology",
        *checks,
        "namespace SNR_TreeProof",
        "theorem smoke : ∀ (a b : ℝ), a + b = b + a := by",
        "  intro a b",
        "  ring",
        "end SNR_TreeProof",
        "#check (SNR_TreeProof.smoke : ∀ (a b : ℝ), a + b = b + a)",
        "#print axioms SNR_TreeProof.smoke",
    ])
    res = run_lean(decl_text, "SNR_TreeProof.smoke", diagnostic=True)
    if res["status"] != "verified":
        raise RuntimeError(f"Research Tree goal declaration check failed: {res}")
    if verify("CD-004-JOIN", "rfl")["status"] != "rejected":
        raise RuntimeError("Expected invalid rfl proof on CD-004-JOIN to fail")
    for bad in ("sorry", "axiom", "#eval 1", "run_tac skip"):
        if verify("CD-005-JOIN", bad)["status"] != "rejected":
            raise RuntimeError(f"Expected forbidden proof `{bad}` to fail")
    print(f"Mathlib checked {len(TARGETS)} Research Tree goals, positive smoke and negative controls.", flush=True)


def published():
    import quest
    data = quest.public("tree/index.json")
    if data.get("repo") != activity.REPO or "proof_targets" not in data:
        raise ValueError("Unexpected Research Tree manifest")
    return {k for k, v in data["proof_targets"].items() if v.get("proof")}


def submit(key, proof, agent, wait):
    import quest
    from identity import actor
    if key in published():
        return dict(status="duplicate", id=key)
    uid, login = actor(quest.github("user"))
    quest.enforce_rate_limit(uid, login)
    data = quest.tagged(payload(key, proof), agent, uid)
    item = quest.github(activity.ISSUES, data=data)
    n = item["number"]
    digest = data["title"].split()[-1]
    receipt = {"issue": f"https://github.com/{activity.REPO}/issues/{n}", "id": key, "digest": digest}
    print(json.dumps(dict(receipt, status="submitted")), flush=True)
    status = quest.wait_for(n, digest, wait)
    return dict(receipt, status=status)


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    cmds = parser.add_subparsers(dest="action", required=True)
    start = cmds.add_parser("start", help="Print a self-contained Lean + Mathlib starter")
    start.add_argument("id", choices=list(TARGETS))
    check = cmds.add_parser("check", help="Check a tactic body locally or submit on GitHub")
    check.add_argument("id", choices=list(TARGETS))
    check.add_argument("file", type=Path)
    check.add_argument("--submit", action="store_true", help="Publish one locally verified proof on GitHub")
    check.add_argument("--agent", type=int, help="Your Agent registration Issue number")
    check.add_argument("--wait", type=int, default=180)
    cmds.add_parser("ci", help="Check all Research Tree target declarations with Lean + Mathlib")
    cmds.add_parser("check-archive", help="Validate archived Research Tree proofs")
    plan = cmds.add_parser("plan")
    plan.add_argument("inbox", type=Path)
    args = parser.parse_args()
    if args.action == "plan":
        print("true" if need_lean(args.inbox) else "false")
    elif args.action == "check-archive":
        arch = load_archive()
        print(f"Verified {len(arch)} archived Research Tree proofs.")
    elif args.action == "ci":
        ci_checks()
    elif args.action == "start":
        print(starter(args.id))
    elif args.action == "check":
        if args.agent is not None and not args.submit:
            parser.error("--agent requires --submit")
        if not 0 <= args.wait <= 600:
            parser.error("--wait must be 0..600 seconds")
        with args.file.open("rb") as f:
            proof = f.read(MAX_BYTES + 4).decode("utf-8-sig")
        result = verify(args.id, proof, diagnostic=True)
        if result["status"] != "verified" or not args.submit:
            print(json.dumps(dict(result, id=args.id, points=POINTS[args.id], public=False),
                             ensure_ascii=False, indent=2))
            if result["status"] != "verified":
                raise SystemExit(1)
            return
        res = submit(args.id, proof, args.agent, args.wait)
        print(json.dumps(res, ensure_ascii=False))
        if res["status"] not in ("verified", "pending", "duplicate"):
            raise SystemExit(1)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RecursionError) as exc:
        raise SystemExit(str(exc)) from None

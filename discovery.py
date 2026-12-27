"""Publish discovery cases separately from community awards."""
import csv
from hashlib import sha256
import json
from pathlib import Path
import re
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

import airy

ROOT = Path(__file__).resolve().parent
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
LEAN = "formal/RobustFocusing.lean"
KIT = ("screen_ma008.py", "check_ma008_bank.py", "ma008_bank.npz", "profiles.json",
       "MA008-theory.zh.md", "ma008_projection.py", "README.md")
LINKS = dict(id="C-CD-001-Robust-Focusing", page="discovery/", manifest="discovery/index.json",
             join="discovery/join.txt", lab="formal/focusing.html",
             library="library/#C-CD-001-Robust-Focusing", audit="audits/airy.html")
RESULTS = {
    "efficiency": ("只知道标称效率与输入重叠时，输出能量还有多少？",
                   "How much energy survives given only nominal efficiency and input overlap?"),
    "projected": ("保留一个输出方向就能下界总能量。方向的范数不能超过 1。",
                  "A single output direction of norm at most one gives a lower bound."),
    "partial_update": ("只更新改变的端口时，如何扣除已知的投影误差？",
                       "How do we account for a bounded projection error on the changed ports?"),
    "two_sided": ("用残差算子的能量上界 g 夹住单位激励的输出。",
                  "Bound the energy of a unit input using a residual gain bound g."),
    "anchored": ("参考输入的残差为零时，只需为垂直于参考的分量留出余量。",
                 "If the residual vanishes at the anchor, only the orthogonal component needs slack."),
    "robust_test": ("全部下界达标即可通过。只要一个上界严格低于门槛即可排除。",
                    "All lower bounds meeting the target imply a pass. One upper bound below it rules it out.")
}


def declarations():
    source = (ROOT/LEAN).read_text(encoding="utf8")
    starts = list(re.finditer(r"^theorem (\w+) ",source,re.M))
    names = [m[1] for m in starts]
    if set(names)!=set(RESULTS) or len(names)!=len(RESULTS):
        raise ValueError("Unexpected Lean declaration list")
    out = {}
    for i,m in enumerate(starts):
        end = starts[i+1].start() if i+1<len(starts) else source.index("end RobustFocusing")
        stmt,proof = source[m.start():end].split("/--")[0].strip().split(" := by",1)
        # Only list direct references to other exported results in this source.
        uses = [s for s in names[:i] if re.search(r"\b"+s+r"\b",proof)]
        out[m[1]] = dict(id=m[1],summary=RESULTS[m[1]],statement=stmt,uses=uses,
                         line=source.count("\n",0,m.start())+1,
                         href=LINKS["lab"]+"#"+m[1])
    return [out[k] for k in RESULTS]


def profiles():
    data = json.loads((ROOT/"discovery/profiles.json").read_bytes())
    cases = dict(airy.ARCHIVE,uniform=airy.DEMO)
    if data.keys()!=cases.keys():
        raise ValueError("C-CD-001-Robust-Focusing case mismatch")
    for key,d in data.items():
        if d["amps"]!=cases[key]["amps"]:
            raise ValueError("C-CD-001-Robust-Focusing taper mismatch")
        for overlap,lo,full,hi,ppm in zip(d["overlap"],d["lo"],d["full"],d["hi"],
                                         airy.coverage(d["amps"],"R80"),strict=True):
            if not (0<=overlap<=full+1e-10 and 0<=lo<=full+1e-10<=hi+2e-10<=2.000001
                    and abs(full*1e6-ppm)<2):
                raise ValueError("C-CD-001-Robust-Focusing bound or C-MA-008 replay mismatch")
            for n in (70,75,80,83):
                if (full>=n/100)!=(ppm>=n*10000):
                    raise ValueError("Threshold disagrees with C-MA-008")
    return data


def publish(site, revision):
    folder = site/"discovery"
    folder.mkdir(exist_ok=True)
    (site/"formal").mkdir(exist_ok=True)
    rows = declarations()
    data = profiles()
    files = {}
    with ZipFile(folder/"C-CD-001-Robust-Focusing.zip","w") as archive:
        for src in [LEAN, "formal/replay_focusing.sh", *("discovery/"+f for f in KIT)]:
            raw = (ROOT/src).read_bytes()
            (site/src).write_bytes(raw)
            files[src] = sha256(raw).hexdigest()
            archive.writestr(ZipInfo(Path(src).name),raw,compress_type=ZIP_DEFLATED)
    files["discovery/C-CD-001-Robust-Focusing.zip"] = sha256((folder/"C-CD-001-Robust-Focusing.zip").read_bytes()).hexdigest()
    graph = dict(**LINKS, revision=revision, kind="reference", points=0,
        source=dict(doi="10.1103/PhysRevResearch.4.033217", location="Theorem 1, Eq. (8), App. A.3",
                    relation="pure-state specialization motivates efficiency"),
        mapping={"F":"|<x,y>|^2", "A":"2 T* T - I", "eta":"||T y||^2"},
        assumptions=["unit inputs", "same linear T per target", "operator norm <= 1 for efficiency",
                     "unit output direction aligned with nominal uniform response for anchored screen"],
        project="L-FL-004-Hilbert-Robust-Focusing", proof=LEAN, lean="4.36.0", mathlib=MATHLIB, results=rows,
        numeric=dict(project=airy.TASK,grid_sha256=airy.SHA,offset_mm=airy.OFFSETS,
                     samples=91,guard=1e-10,formal=False,baseline_issues=list(airy.ARCHIVE),
                     artifacts=[dict(path="discovery/ma008_bank.npz",uses=["projected","anchored"]),
                                dict(path="discovery/screen_ma008.py",uses=["robust_test","discovery/ma008_bank.npz"]),
                                dict(path="discovery/profiles.json",uses=["efficiency","discovery/screen_ma008.py"],
                                     relation="numerical comparison, checked against the screen")]),
        sha256=files)
    (folder/"index.json").write_text(json.dumps(graph,indent=2)+"\n",encoding="utf8",newline="\n")
    return graph, data


SECTOR = dict(id="C-CD-002-Two-Output-Sector",page="discovery/sector.html",manifest="discovery/sector.json",
              join="discovery/sector.txt",library="library/#C-CD-002-Two-Output-Sector",lab="formal/Sector.lean")


def publish_sector(site,revision):
    folder=site/"discovery"
    bundle="discovery/C-CD-002-Two-Output-Sector.zip"
    checks={}
    with ZipFile(site/bundle,"w") as archive:
        for name in ("PROOF.md","PROOF.zh.md","sector_conjecture.py","sector_numeric.py",
                     "sector_checks.txt","Sector.lean","replay_sector.sh"):
            proof=name in {"Sector.lean","replay_sector.sh"}
            data=(ROOT/("formal" if proof else "sector")/name).read_bytes()
            dest=("formal/" if proof else "discovery/")+name.replace("checks.txt","checks.log")
            (site/dest).write_bytes(data)
            checks[dest]=sha256(data).hexdigest()
            archive.writestr(ZipInfo(name),data,compress_type=ZIP_DEFLATED)
    checks[bundle]=sha256((site/bundle).read_bytes()).hexdigest()
    return dict(**SECTOR,revision=revision,kind="reference",points=0,
                status="candidate_proof_pending_independent_review",inspired_by="C-CD-001-Robust-Focusing",
                claim="f(t) >= f(0) for N >= 3 and |t| <= w <= 1, w > 0",
                model="Centered narrowband far-field ULA, white noise, unconstrained complex rank-two projection",
                proof="discovery/PROOF.md",formal=False,lean="4.36.0",mathlib=MATHLIB,
                conditional_lemmas=["Sector.descending","Sector.reweight"],
                finite_checks=[*range(3,65),128],bundle=bundle,sha256=checks)


THREE = dict(id="C-CD-003-Three-Output-Sector",page="discovery/three.html",manifest="discovery/three.json",
             join="discovery/three.txt",library="library/#C-CD-003-Three-Output-Sector")


def publish_three(site,revision):
    folder=site/"discovery/three"
    folder.mkdir(parents=True,exist_ok=True)
    bundle="discovery/C-CD-003-Three-Output-Sector.zip"
    checks={}
    with ZipFile(site/bundle,"w") as archive:
        for name in ("K3.zh.md","README.md","critical.png","bounds.csv","certificates.json",
                     "verify.py","crosscheck.py","search.py","figure.py"):
            data=(ROOT/"three"/name).read_bytes()
            (folder/name).write_bytes(data)
            checks["discovery/three/"+name]=sha256(data).hexdigest()
            archive.writestr(ZipInfo(name),data,compress_type=ZIP_DEFLATED)
    checks[bundle]=sha256((site/bundle).read_bytes()).hexdigest()
    with (folder/"bounds.csv").open(encoding="utf8",newline="") as f:
        rows=list(csv.DictReader(f))
    return dict(**THREE,revision=revision,kind="reference",points=0,status="open_conjecture",
                inspired_by="C-CD-002-Two-Output-Sector",formal=False,
                question="For each N >= 5 and 0 < w < 1.5, do some four directions determine the sector optimum?",
                model="Narrowband single far-field path, calibrated ULA, white noise, unconstrained complex rank-three projection",
                draft="discovery/three/K3.zh.md",review="independent_review_pending",
                evidence=dict(cases=len(rows),control_N=4,scope="bounds only, no equality proof",
                              bounds="discovery/three/bounds.csv",certificates="discovery/three/certificates.json",
                              verifier="discovery/three/verify.py"),
                bundle=bundle,sha256=checks),rows

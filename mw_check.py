"""Only fixed Lean statements and a bounded tactic body can enter the checker."""
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

from identity import actor
from mw_tasks import ROOT, VERSION
from proof_projects import BY_KEY, TASKS, source
from score import read_object

PREFIX = "SNR Lean | "
MAX_BYTES = 4096
MAX_USER_FAILURES = 3
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
# Filter for ordinary proof scripts. The CI process also runs in an isolated container.
TACTICS = set("""intro intros rfl simp simpa rw rwa unfold constructor grind apply exact
    have rcases obtain specialize change refine cases induction show assumption subst decide left right
    by_cases exfalso revert contradiction funext congr split dsimp suffices generalize
    first solve done trivial injection ext casesm rename_i exists""".split())
WORDS = TACTICS | set("""by at with from using only this as fun let False True And Or Exists
    Eq Iff Not Prod mk fst snd symm trans ext mp mpr inl inr le lt neg ne
    id congrArg congrFun absurd False.elim of x y z all_goals skip
    Ports Coupled RoundTrip Transmits Passive Lossless Reciprocal S waves loop det direct
    residual power Vec Mat act feedback minor ll lr rl rr L M R Rat
    Jet prod phase slope val gram info Int inside same readout error center weight sq close fit property
    Type Nat List Prop nil cons length map absR sqR countR sumR sumZip evalZip dotR l1R l2sqR taperR
    allPos allNonneg allLe boundedBy coverBound schur2 H X Y
    add cap cost cov data dec err loss meas smul sub target thresh zsq""".split())
NAMES = re.compile(r"[a-z][0-9']{0,4}|h[a-z0-9_']{0,16}|[a-z][a-z]'?|[a-z]_[a-z0-9_]{1,10}|_")
TOKEN = re.compile(r"[A-Za-z_][a-zA-Z0-9_']*|[0-9]+|[ .,:=+*/^()<>≤≥≠¬∧∨→↔←⟨⟩\[\]{}?·-]")


def clean(proof):
    if type(proof) is not str or not 0 < len(proof.encode("utf8")) <= MAX_BYTES:
        raise ValueError("Expected a proof body of 1 to 4096 UTF-8 bytes")
    proof=proof.replace("\r\n","\n").strip("\n").rstrip(" \n")
    lines=proof.split("\n")
    if not proof or lines[0].startswith(" ") or len(lines)>80:
        raise ValueError("Start at column one and use at most 80 lines")
    for n,line in enumerate(lines,1):
        if not line.strip(" "):
            continue
        tokens=TOKEN.findall(line)
        if ("".join(tokens)!=line or len(line)>320 or any(x in line for x in ("--","/-","-/",".."))
                or line.lstrip(" ·").split(" ",1)[0] not in TACTICS):
            raise ValueError(f"Line {n}: expected an allowed tactic without comments or commands")
        prev=""
        for token in tokens:
            if token[0].isalpha() or token[0]=="_":
                if token not in WORDS and token not in TASKS and not NAMES.fullmatch(token) and not (
                        prev=="Rat." and re.fullmatch("[a-z_0-9]{1,70}",token)):
                    raise ValueError(f"Line {n}: name outside the supported proof vocabulary: {token}")
            if token.isdigit() and len(token)>4:
                raise ValueError("Use small numerals")
            prev="Rat." if prev=="Rat" and token=="." else token
    return proof


def payload(key,proof):
    if type(key) is not str or key not in TASKS:
        raise ValueError("Unknown proof task")
    project=BY_KEY[key].PROJECT
    obj={"project":project,"id":key,"proof":clean(proof)}
    body=json.dumps(obj,ensure_ascii=False,sort_keys=True,separators=(",",":"))
    digest=hashlib.sha256(body.encode("utf8")).hexdigest()[:20]
    return dict(title=PREFIX+project+" | "+key+" | "+digest,body=body)


def parse(item):
    raw=item.get("body")
    if type(raw) is not str or len(raw.encode("utf8"))>8192:
        raise ValueError("Invalid record size")
    data=json.loads(raw,object_pairs_hook=read_object)
    if type(data) is not dict or set(data)!={"project","id","proof"}:
        raise ValueError("Invalid record")
    expected=payload(data["id"],data["proof"])
    if data["project"]!=BY_KEY[data["id"]].PROJECT or item["title"]!=expected["title"]:
        raise ValueError("Fingerprint mismatch")
    return data["id"],clean(data["proof"])


def axiom_report(output,name):
    # Only accept Lean's own report for the expected declaration.
    reports=re.findall(r"^'"+re.escape(name)+r"' (does not depend on any axioms|depends on axioms: \[[^\]\r\n]*\])\s*$",output,re.M)
    if len(reports)!=1:
        return None
    if reports[0].startswith("does not"):
        return []
    deps=reports[0].split("[",1)[1][:-1].split(", ")
    return sorted(deps) if set(deps)<=STANDARD else None


@lru_cache
def compiler():
    if os.getenv("GITHUB_ACTIONS")=="true":
        home=os.environ.get("SNR_LEAN_HOME")
        if not home or not Path(home,"bin","lean").is_file():
            raise RuntimeError("Lean CI sandbox is not configured")
        image=(ROOT/"formal"/"image.txt").read_text().strip()
        return ["docker","run","--rm","--pull=never","--network=none","--read-only",
                "--user=65534:65534","--cap-drop=ALL","--security-opt=no-new-privileges",
                "--pids-limit=64","--cpus=1","--memory=1400m","--memory-swap=1400m",
                "--mount",f"type=bind,src={home},dst=/lean,readonly","-i",image,"/lean/bin/lean"]
    tool="leanprover/lean4:v"+VERSION
    binary=os.environ.get("SNR_LEAN")
    if not binary:
        default=Path(os.getenv("ELAN_HOME",Path.home()/".elan"))/"toolchains"/tool.replace("/", "--").replace(":","---")/"bin"
        binary=str(default/("lean.exe" if os.name=="nt" else "lean"))
        if not Path(binary).is_file():
            binary="lean"
    try:
        version=subprocess.check_output([binary,"--short-version"],cwd=ROOT/"formal",
                                        timeout=20,stderr=subprocess.DEVNULL).decode().strip()
    except (subprocess.SubprocessError,OSError) as exc:
        raise ValueError(f"Install Lean first: elan toolchain install {tool}") from exc
    if version!=VERSION:
        raise ValueError(f"Expected Lean {VERSION}, received {version}")
    return [binary]


def run_lean(text, names, *, diagnostic=False, direct=()):
    command=compiler()+["--stdin","-j1","-M1024","-T400000"]
    # The CI container receives only a read-only Lean installation and stdin.
    with tempfile.TemporaryDirectory() as folder, tempfile.TemporaryFile() as log:
        try:
            proc=subprocess.run(command,input=text.encode("utf8"),stdout=log,stderr=log,
                                cwd=folder,timeout=20)
        except subprocess.TimeoutExpired:
            return dict(status="timeout")
        log.seek(0)
        output=log.read(65537).decode("utf8","replace")
    if proc.returncode in (125,126,127):
        raise RuntimeError("Lean container failed to start")
    deps=[axiom_report(output,name) for name in names]
    if proc.returncode or len(output)>65536 or None in deps:
        return dict(status="rejected",**({"diagnostic":output[:3000]} if diagnostic else {}))
    result=dict(status="verified",axioms=sorted(set().union(*deps)))
    if direct:
        used=re.findall(r"^SNR_DIRECT ([A-Z]{2}[0-9]{2})\s*$",output,re.M)
        if sorted(used)!=sorted(direct):
            return dict(status="rejected",diagnostic="A named dependency is absent from the compiled proof")
        result["uses"]=sorted(used)
    return result


def dependencies(key,proof):
    refs=sorted(set(TOKEN.findall(proof)) & TASKS.keys())
    if any(k>=key or BY_KEY[k]!=BY_KEY[key] or k not in TASKS[key]["related"] for k in refs):
        raise ValueError("Use only earlier related lemmas in this project")
    return refs


def linked_source(key,proof,winners):
    """Rebuild the verified prerequisite closure in order, without importing user files."""
    needed=set()
    def include(k):
        if k in needed:
            return
        if k not in winners or winners[k]["status"]!="verified":
            raise ValueError("Missing verified prerequisite: "+k)
        needed.add(k)
        for child in dependencies(k,clean(winners[k]["proof"])):
            include(child)
    for k in dependencies(key,proof):
        include(k)
    blocks=[]
    for k in sorted(needed):
        body=clean(winners[k]["proof"])
        blocks.append(TASKS[k]["statement"]+"\n  "+body.replace("\n","\n  "))
    main=source(key,proof)
    return main.replace(TASKS[key]["statement"],"\n\n".join(blocks+[TASKS[key]["statement"]]),1)


def verify(key,proof,diagnostic=False,*,winners=None):
    proof=clean(proof)
    ns=BY_KEY[key].NAMESPACE
    name=ns+"."+key
    try:
        refs=dependencies(key,proof)
        if not refs:
            return run_lean(source(key,proof),[name],diagnostic=diagnostic)
        if winners is None:
            # Offline preflight only. Bind fixed statements as explicit hypotheses.
            # Public acceptance always recompiles the actual upstream proofs below.
            params=[]
            for k in refs:
                args,goal=TASKS[k]["statement"].removesuffix(" := by").split(") :",1)
                params.append("("+k+" : ∀ "+args.removeprefix("theorem "+k+" ")+"), "+goal+")")
            text=source(key,proof).replace("theorem "+key+" ","theorem "+key+" "+" ".join(params)+" ",1)
            result=run_lean(text,[name],diagnostic=diagnostic)
            return dict(result,requires=refs)
        text=linked_source(key,proof,winners)
    except ValueError as e:
        return dict(status="rejected",diagnostic=str(e))
    text="import Lean.Elab.Command\nimport Lean.Meta.Transform\nimport Lean.Util.FoldConsts\n"+text
    text+="""
run_cmd do
  let env ← Lean.getEnv
  let some (.thmInfo th) := env.find? (Lean.Name.mkSimple "%s" |>.str "%s")
    | throwError "missing declaration"
  let reduced ← Lean.Elab.Command.liftTermElabM (Lean.Meta.zetaReduce th.value)
  for dep in reduced.getUsedConstants do
    if dep.getPrefix == Lean.Name.mkSimple "%s" then
      IO.println ("SNR_DIRECT " ++ dep.getString!)
""" % (ns,key,ns)
    return run_lean(text,[name],diagnostic=diagnostic,direct=refs)


def reference():
    text=(ROOT/"formal"/"WeakReflection.lean").read_text(encoding="utf8")
    names=["WeakReflection."+n for n in ("power_loss","product_if_no_loop","waves_exist",
           "uniform_rank_iff","example_40_401","arbitrarily_weak","from_waves")]
    return run_lean(text,names,diagnostic=True)


def ledger(issues,enabled=False):
    winners,receipts,user_failures={},{},{}
    attempts=0
    start=time.monotonic()
    for item in sorted(issues,key=lambda i:i["number"]):
        if not item["title"].startswith(PREFIX):
            continue
        number=item["number"]
        rec=receipts[str(number)]={"status":"invalid"}
        try:
            uid,user=actor(item["user"])
            key,proof=parse(item)
        except (ValueError,RecursionError,OverflowError):
            continue
        digest=item["title"].split()[-1]
        rec.update(task=BY_KEY[key].PROJECT,id=key,owner_id=uid,agent=item.get("agent"),digest=digest)
        if key in winners:
            rec.update(status="duplicate",first=winners[key]["issue"])
            continue
        if not enabled:
            rec.update(status="pending")
            continue
        if user_failures.get(uid,0)>=MAX_USER_FAILURES:
            rec.update(status="rate_limited",reason="user_failure_quota")
            continue
        if attempts>=64 or time.monotonic()-start>220:
            rec.update(status="deferred")
            continue
        attempts+=1
        result=verify(key,proof,winners=winners)
        rec.update(result)
        if result["status"]=="verified":
            winners[key]=dict(rec,issue=number,user=user,proof=proof)
        else:
            user_failures[uid]=user_failures.get(uid,0)+1
    return winners,receipts

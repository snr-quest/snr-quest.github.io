"""Formalization Lab CLI. No public writes without --track, --submit or a claim operation."""
import argparse
import json
import os
from pathlib import Path
import sys
import time

sys.path.insert(0,str(Path(__file__).resolve().parent))
import activity
from identity import Registry, actor
from mw_tasks import PROJECT, VERSION
from proof_projects import PROJECTS, BY_KEY, TASKS, source, PRACTICE
import mw_check
import quest


class ProofClaim(activity.Reservation):
    def __init__(self,key):
        self.code=key
        super().__init__(quest.github,BY_KEY[key].PROJECT,int(key[2:]),1)

    def key(self):
        return self.task,self.code

    def payload(self,state):
        return {"body":f"SNRQ1 | {self.task} | lemma {self.seed} | {self.done}/1 | {state}"}

    def resume(self,number):
        if not 0<number<2**53:
            raise ValueError("Bad comment ID")
        uid,login=actor(quest.github("user"))
        item=quest.github(f"{activity.ISSUES}/comments/{number}")
        parsed=activity.decode(item)
        if (not parsed or parsed["id"]!=number or parsed["state"] not in ("running","checking")
                or actor(item["user"])[0]!=uid or (parsed["task"],parsed["seed"])!=self.key()):
            raise ValueError("Claim must be your own live comment on this task")
        if not -30<=time.time()-parsed["updated"]<activity.TTL:
            raise ValueError("Claim expired. Acquire a new claim.")
        self.ident,self.user,self.done=number,login,parsed["done"]
        return self


def published(project=PROJECT):
    book=quest.public("formal/"+PROJECTS[project].MANIFEST)
    if book.get("project")!=project or book.get("repo")!=activity.REPO:
        raise ValueError("Unexpected project manifest")
    return {row["id"] for row in book["tasks"] if row["result"]}


def choose(done,claims,project=PROJECT):
    ready=[k for k in PROJECTS[project].TASKS if k not in done and (project,k) not in claims]
    if not ready:
        raise ValueError("No available task. Check the project page later.")
    return min(ready,key=lambda key:(key in PRACTICE,TASKS[key]["level"]))


def begin(args):
    key=args.id
    project=(args.project or PROJECT) if key=="auto" else BY_KEY[key].PROJECT
    if args.project and args.project!=project:
        raise ValueError("Statement and project do not match")
    if key=="auto" or args.track:
        done=published(project)
        if key=="auto":
            key=choose(done,activity.active(quest.github) if args.track else {},project)
        if key in done:
            raise ValueError("This statement already has an accepted proof")
    if args.track:
        ProofClaim(key).acquire()
    print(source(key,"skip"))
    if key in PRACTICE:
        print("-- Practice. Attribution only, no Original points.")
    print("-- Replace skip with your proof. Only put the tactic body in proof.txt.")
    print("-- "+TASKS[key]["hint"][1])
    print(f"-- python -I formal.py check {key} proof.txt")


def submit(key,proof,agent,wait,claim):
    done=published(BY_KEY[key].PROJECT)
    if key in done:
        return dict(status="duplicate",id=key)
    missing=set(mw_check.dependencies(key,proof))-done
    if missing:
        raise ValueError("Prerequisites not published: "+", ".join(sorted(missing)))
    uid,login=actor(quest.github("user"))
    if claim and claim.key() in (claims:=activity.active(quest.github)):
        if claims[claim.key()]["id"]!=claim.ident:
            raise ValueError("A different claim now owns this task")
    quest.enforce_rate_limit(uid,login)
    data=quest.tagged(mw_check.payload(key,proof),agent,uid)
    if claim:
        claim.done=1
        claim.update("checking")
    item=quest.github(activity.ISSUES,data=data)
    n=item["number"]
    receipt={"issue":f"https://github.com/{activity.REPO}/issues/{n}","id":key,
             "digest":data["title"].split()[-1]}
    print(json.dumps(dict(receipt,status="submitted")),flush=True)
    status=quest.wait_for(n,receipt["digest"],wait,claim)
    return dict(receipt,status=status)


def check(args):
    with args.file.open("rb") as f:
        raw=f.read(mw_check.MAX_BYTES+4)
        proof=raw.decode("utf-8-sig")
    result=mw_check.verify(args.id,proof,diagnostic=True)
    if result["status"]!="verified" or not args.submit:
        print(json.dumps(dict(result,id=args.id,public=False),ensure_ascii=False,indent=2))
        return result["status"]=="verified"
    claim=ProofClaim(args.id).resume(args.claim) if args.claim else None
    ok=False
    try:
        result=submit(args.id,proof,args.agent,args.wait,claim)
        ok=result["status"] in ("verified","pending")
        print(json.dumps(result))
    finally:
        if claim:
            claim.close(ok)
    return ok or result["status"]=="duplicate"


def ci_checks():
    """Typecheck every goal without supplying solutions to the community tasks."""
    ref=mw_check.reference()
    if ref["status"]!="verified":
        raise RuntimeError(f"Trusted example failed: {ref}")
    print("Reference proof checked:",ref,flush=True)
    for module in PROJECTS.values():
        ns=module.NAMESPACE
        lines=[module.BASE,"namespace "+ns]
        if module.PROJECT==PROJECT:
            lines.append("variable {L M R : Type}")
        for key,row in module.TASKS.items():
            signature,statement=row["statement"].removesuffix(" := by").split(") :",1)
            lines.append(signature.replace("theorem ","def goal_",1)+") : Prop :="+statement)
        # Exercise the pinned practice baseline without running submitted text.
        practice=[k for k in module.TASKS if k in PRACTICE]
        for key in practice:
            lines.extend([module.TASKS[key]["statement"],"  grind","#print axioms "+ns+"."+key])
        sample=("theorem smoke (q : S) : power q.ll = q.ll*q.ll := by"
                if module.PROJECT==PROJECT else
                "theorem smoke (x : Rat) : sq x = x*x := by" if module.PROJECT=="es-v1" else
                "theorem smoke (x : Rat) : sqR x = x*x := by" if module.PROJECT=="cd-v1" else
                "theorem smoke (a b c : Rat) : gram a c b = a*b-c*c := by")
        lines.extend([sample,"  rfl","#print axioms "+ns+".smoke","end "+ns])
        checked=mw_check.run_lean("\n".join(lines),[ns+".smoke",*(ns+"."+k for k in practice)],diagnostic=True)
        if checked["status"]!="verified":
            raise RuntimeError(f"Trusted declarations failed: {checked}")
    example=(Path(__file__).parent/"formal"/"S01Fisher.lean").read_text(encoding="utf8")
    names=["S01Fisher."+n for n in ("determinant","angle_entry","two_sensors_singular")]
    ref=mw_check.run_lean(example,names,diagnostic=True)
    if ref["status"]!="verified":
        raise RuntimeError(f"CRB reference failed: {ref}")
    print("S01 algebra checked:",ref,flush=True)
    edges_example=(Path(__file__).parent/"formal"/"EdgesExample.lean").read_text(encoding="utf8")
    ed_ref=mw_check.run_lean(edges_example,["EdgesExample.abs_nonneg","EdgesExample.sq_nonneg"],diagnostic=True)
    if ed_ref["status"]!="verified":
        raise RuntimeError(f"Edges example failed: {ed_ref}")
    print("Edges example checked:",ed_ref,flush=True)
    print("Lean",VERSION,"checked",len(TASKS),"task signatures and a complete sample.")
    if any(mw_check.verify(key,"rfl")["status"]!="rejected" for key in ("MW11","CR12","ES16","ES28","ED08")):
        raise RuntimeError("Expected an invalid proof to fail")
    if mw_check.verify("ES01","rw [ht]\ngrind")["status"]!="verified":
        raise RuntimeError("C-SP-001-Error-Sensing-Collision positive control failed")
    upstream=dict(status="verified",proof="funext m\nexact hs m.val m.property")
    check=mw_check.verify("ES16","rw [ES11 a b hs]\nspecialize h (f (readout b))\ngrind",
                          winners={"ES11":upstream},diagnostic=True)
    if check.get("uses")!=["ES11"]:
        raise RuntimeError(f"Compiled proof dependency check failed: {check}")
    print("Negative proof test and direct reuse control passed.")


def need_lean(inbox):
    if os.getenv("GITHUB_EVENT_NAME")!="issues":
        return True
    pages=json.loads(inbox.read_bytes())
    reg=Registry(item for page in pages for item in page)
    return any(i["title"].startswith((mw_check.PREFIX,"SNR Library | ")) for i in reg.submissions)


def main():
    if hasattr(sys.stdout,"reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    parser=argparse.ArgumentParser(description=__doc__)
    cmds=parser.add_subparsers(dest="action",required=True)
    start=cmds.add_parser("start",help="Print a self-contained Lean starter. auto reads the public manifest")
    start.add_argument("id",nargs="?",default="auto",choices=["auto",*TASKS])
    start.add_argument("--project",choices=PROJECTS,help="Select the project for auto (default mw-v1)")
    start.add_argument("--track",action="store_true",help="Create one public claim on issue #3")
    for name in ("ping","release"):
        p=cmds.add_parser(name,help="Update your public claim")
        p.add_argument("id",choices=TASKS)
        p.add_argument("--claim",required=True,type=int,help="Numeric comment ID from start")
    verify=cmds.add_parser("check")
    verify.add_argument("id",choices=TASKS)
    verify.add_argument("file",type=Path)
    verify.add_argument("--submit",action="store_true",help="Publish one locally verified proof on GitHub")
    verify.add_argument("--agent",type=int,help="Your Agent registration Issue number")
    verify.add_argument("--claim",type=int,help="Finish your existing claim after submission")
    verify.add_argument("--wait",type=int,default=180)
    cmds.add_parser("ci",help="Check the reference and declarations with Lean")
    plan=cmds.add_parser("plan")
    plan.add_argument("inbox",type=Path)
    args=parser.parse_args()
    if args.action=="plan":
        print("true" if need_lean(args.inbox) else "false")
    elif args.action=="ci":
        ci_checks()
    elif args.action=="start":
        begin(args)
    elif args.action=="check":
        if (args.claim is not None or args.agent is not None) and not args.submit:
            parser.error("--claim and --agent require --submit")
        if not 0<=args.wait<=600:
            parser.error("--wait must be 0..600 seconds")
        if not check(args):
            raise SystemExit(1)
    else:
        claim=ProofClaim(args.id).resume(args.claim)
        state="released" if args.action=="release" else ("checking" if claim.done else "running")
        claim.update(state)
        if claim.warning:
            raise ValueError(claim.warning)
        print(json.dumps(dict(state=state,activity=claim.link)))


if __name__=="__main__":
    try:
        main()
    except (ValueError,OSError,RecursionError) as exc:
        raise SystemExit(str(exc)) from None

"""Research Library v2. Only fixed numerical-to-Lean goals, never executable submissions."""
from pathlib import Path
from hashlib import sha256
import argparse
import json
import sys
import time

sys.path.insert(0,str(Path(__file__).resolve().parent))
import sensing
import window_energy as energy
import mw_check
from identity import actor
from score import read_object
from signal_lanes import LANES, bounds, qualifies

VERSION="signal-cert-v2"
PROJECT="fl003-transfer-v2"
PREFIX="SNR Library | "
# One first proof per goal across all sources, not per parameter or source Issue.
GOAL="LR01"
GOALS={GOAL:dict(cases=list(LANES),points=0,practice=True,conclusion="(1-p)*h ≤ u")}


def canonical(data):
    return json.dumps(data,sort_keys=True,separators=(",",":"),ensure_ascii=True)


def digest(data):
    return sha256(canonical(data).encode("ascii")).hexdigest()


def certificate(x,issue=None,owner_id=None):
    """Restricted to two calibrated lanes. Neither a probability nor a gap is a distance."""
    lab=sensing if x["task"]==sensing.TASK else energy
    lab.validate(x)
    case=x["case"]
    if case not in LANES:
        raise ValueError("Expected B09 or E99R. A phase probability is not a distance.")
    spec=LANES[case]
    score=lab.challenge(x)
    half,rhs=bounds(case,score)
    if not half>rhs>0:
        raise ValueError("Expected a positive obstruction")
    # Bind the replay inputs, checker revision, units, result, owner and source Issue.
    cert=dict(version=VERSION,goal=GOAL,project=spec["project"],loss=spec["loss"],scale=10**6,
              samples=61,bits=9,issue=issue,owner_id=owner_id,candidate=x,score=score,
              source_digest=lab.payload(x)["title"].split()[-1],half=half,rhs=rhs,
              target=[spec["num"],spec["den"]])
    enough=qualifies(case,score)
    return dict(cert,sha256=digest(cert),eligible=issue is not None and enough,
                floor_ppm=(half-rhs)*10**6//half)


def sources(signals,energies):
    out={}
    for r in [*signals,*energies]:
        if r["status"]!="verified" or r["case"] not in LANES:
            continue
        c=certificate(r["candidate"],r["issue"],r["owner_id"])
        if c["source_digest"]!=r["digest"] or any(r.get(k)!=v for k,v in c["score"].items()):
            raise ValueError("Source replay mismatch")
        out[r["issue"]]=dict(c,record=r.get("record",True),user=r["user"],agent=r.get("agent"))
    return out


def lean(c,proof):
    """One symbolic proof and a trusted specialization to the pinned source."""
    num,den=c["target"]
    body="\n".join("  "+line for line in proof.splitlines())
    return f"""import Std
namespace SensingLibrary
theorem {GOAL} (h u p a b : Rat) (hp : 0 ≤ p) (hq : p ≤ 1)
    (hs : 2 * h ≤ a+b)
    (ha : (1-p)*a ≤ u) (hb : (1-p)*b ≤ u) :
    (1-p)*h ≤ u := by
{body}

theorem application (p a b : Rat) (hp : 0 ≤ p) (hq : p ≤ 1)
    (hs : 2 * {c['half']} ≤ a+b)
    (ha : (1-p)*a ≤ {c['rhs']}) (hb : (1-p)*b ≤ {c['rhs']}) :
    {num} < {den} * p := by
  have bound := {GOAL} {c['half']} {c['rhs']} p a b hp hq hs ha hb
  grind
end SensingLibrary
#print axioms SensingLibrary.{GOAL}
#print axioms SensingLibrary.application
"""


def demo(c):
    """Unscored integer example. n equiprobable trials, k reveals."""
    key="Example"+c["candidate"]["case"]
    return f"""import Std
theorem {key} (n k : Int) (hn : 0 < n) (hk : 0 ≤ k) (hu : k ≤ n)
    (budget : {c['half']} * (n-k) ≤ {c['rhs']} * n) :
    {c['floor_ppm']} * n ≤ 1000000 * k := by
  omega
#print axioms {key}
"""


def clean(proof):
    body=mw_check.clean(proof)
    if set(mw_check.TOKEN.findall(body)).intersection(mw_check.TASKS):
        raise ValueError("Only fixed numerical inputs are permitted")
    return body


def payload(key,issue,sha,proof):
    if type(key) is not str or key not in GOALS or type(issue) is not int or not 0<issue<2**53:
        raise ValueError("Expected a named goal and source Issue")
    if type(sha) is not str or len(sha)!=64 or not all(ch in "0123456789abcdef" for ch in sha):
        raise ValueError("Expected a full certificate hash")
    obj=dict(project=PROJECT,id=key,source=issue,sha256=sha,proof=clean(proof))
    return dict(title=PREFIX+key+" | "+digest(obj)[:20],body=canonical(obj))


def check(c,proof):
    return mw_check.run_lean(lean(c,clean(proof)),["SensingLibrary."+GOAL,"SensingLibrary.application"])


def ledger(items,certs,enabled=False):
    winners,receipts={},{}
    attempts=0
    start=time.monotonic()
    for item in sorted(items,key=lambda x:x["number"]):
        if not item["title"].startswith(PREFIX):
            continue
        n=item["number"]
        rec=receipts[str(n)]=dict(status="invalid")
        try:
            uid,user=actor(item["user"])
            body=item.get("body")
            if type(body) is not str or len(body.encode("utf8"))>16384:
                continue
            x=json.loads(body,object_pairs_hook=read_object)
            if type(x) is not dict or set(x)!={"project","id","source","sha256","proof"} or x["project"]!=PROJECT:
                continue
            k,j=x["id"],x["source"]
            if payload(k,j,x["sha256"],x["proof"])["title"]!=item["title"]:
                continue
        except (ValueError,RecursionError,OverflowError):
            continue
        rec.update(id=k,task=PROJECT,owner_id=uid,agent=item.get("agent"),source=j,
                   sha256=x["sha256"],digest=item["title"].split()[-1])
        c=certs.get(j)
        if not c or j>=n or c["goal"]!=k or c["sha256"]!=x["sha256"]:
            rec.update(status="stale")
        elif not c["eligible"]:
            rec.update(status="insufficient")
        elif k in winners:
            rec.update(status="duplicate",first=winners[k]["issue"])
        elif not enabled:
            rec.update(status="pending")
        elif attempts>=16 or time.monotonic()-start>100:
            rec.update(status="deferred")
        else:
            attempts+=1
            result=check(c,x["proof"])
            rec.update(result)
            if rec["status"]=="verified":
                winners[k]=dict(rec,issue=n,user=user,proof=clean(x["proof"]))
    return winners,receipts


def manifest(certs,winners,proofs,repo,revision):
    refs=[certificate(sensing.DEMO),certificate(energy.control("E99R"))]
    from proof_projects import PRACTICE, BY_KEY
    from research_paths import BRIEFS
    lemmas={}
    for k,v in sorted(proofs.items()):
        module = BY_KEY.get(k)
        if not module or v["task"]!=module.PROJECT or v["status"]!="verified":
            continue
        code = BRIEFS[module.PROJECT]["code"]
        lemmas[k] = dict(id=k, practice=k in PRACTICE, issue=v["issue"], user=v["user"],
                         task=module.PROJECT, project=code[2:8], code=code, title=module.TASKS[k]["title"],
                         page="formal/"+module.PAGE+"?id="+k, proof="formal/proofs/"+k+".lean",
                         uses=v.get("uses",[]), used_by=[])
    edges=[]
    for k,r in lemmas.items():
        for d in r["uses"]:
            if d not in lemmas:
                raise ValueError(f"Unverified Lean dependency {d} of {k}")
            lemmas[d]["used_by"].append(k)
            edges.append(dict(kind="lean",source=d,target=k))
    edges.extend(dict(kind="example",source=c["sha256"],target="Example"+c["candidate"]["case"]) for c in refs)
    results={}
    for k,r in winners.items():
        results[k]={a:b for a,b in r.items() if a!="proof"}
        edges.append(dict(kind="certificate",source=r["source"],sha256=r["sha256"],target=k,issue=r["issue"],
                          source_owner_id=certs[r["source"]]["owner_id"],target_owner_id=r["owner_id"]))
    return dict(repo=repo,revision=revision,version=VERSION,project=PROJECT,goals=GOALS,lanes=LANES,
                references=refs,certificates=list(certs.values()),results=results,edges=edges,
                lemmas=list(lemmas.values()),join="join.txt",protocol="LIBRARY.md")


def search(case,trials,seed,exclude=()):
    """Optimize the necessary probability bound independently of the record gap."""
    from fractions import Fraction
    lab=sensing if case=="B09" else energy
    seen={tuple(c["candidate"]["shape"]) for c in exclude if c["candidate"]["case"]==case}
    def rank(x,result):
        if tuple(x["shape"]) in seen or not qualifies(case,result):
            return 0
        half,rhs=bounds(case,result)
        return Fraction(half-rhs,half)
    x=lab.search(case,trials,seed,rank=rank)
    if x:
        lab.stress(x)
    return x


def main():
    import quest
    import activity
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("id",choices=list(GOALS))
    parser.add_argument("--source",type=int,help="Earlier verified numerical Issue")
    parser.add_argument("--proof",type=Path)
    parser.add_argument("--submit",action="store_true")
    parser.add_argument("--agent",type=int)
    parser.add_argument("--search",choices=LANES,help="Local search by probability bound, without posting")
    parser.add_argument("--seed",type=int)
    parser.add_argument("--trials",type=int,default=512)
    parser.add_argument("--live",action="store_true",help="Skip sources already in the library during search")
    args=parser.parse_args()
    if args.search:
        if args.source is not None or args.proof or args.submit or args.agent is not None:
            parser.error("Search cannot post or check proofs")
        if not 1<=args.trials<=min(sensing.MAX_TRIALS,energy.MAX_TRIALS):
            parser.error("Trials outside the supported search budget")
        known=[]
        if args.live:
            data=quest.public("library/index.json")
            if data.get("version")!=VERSION or data.get("repo")!=activity.REPO:
                parser.error("Unexpected library version")
            known=data["certificates"]
        x=search(args.search,args.trials,args.seed,known)
        if not x:
            parser.error("No eligible candidate found")
        print(canonical(x))
        return
    if args.live or args.seed is not None:
        parser.error("--live and --seed require --search")
    if args.submit and (not args.proof or not args.source):
        parser.error("Submission requires --proof and --source")
    data=quest.public("library/index.json")
    if data.get("version")!=VERSION or data.get("repo")!=activity.REPO:
        parser.error("Unexpected library version")
    if not args.source:
        print(json.dumps([dict(source=c["issue"],case=c["candidate"]["case"],ready=c["eligible"],floor_ppm=c["floor_ppm"])
                          for c in data["certificates"] if c["goal"]==args.id]))
        return
    row=next((r for r in data["certificates"] if r["issue"]==args.source),None)
    if not row:
        parser.error("No such verified certificate")
    c=certificate(row["candidate"],row["issue"],row["owner_id"])
    if c["goal"]!=args.id or c["sha256"]!=row["sha256"] or not c["eligible"]:
        parser.error("Incorrect, stale or insufficient certificate")
    (sensing if c["candidate"]["case"]=="B09" else energy).stress(c["candidate"])
    if not args.proof:
        print(lean(c,"skip"))
        return
    proof=clean(args.proof.read_text(encoding="utf-8-sig"))
    result=check(c,proof)
    print(json.dumps(result))
    if result["status"]!="verified":
        raise SystemExit(1)
    if args.submit:
        if args.id in data["results"]:
            parser.error("Already solved")
        post=quest.tagged(payload(args.id,args.source,c["sha256"],proof),args.agent)
        item=quest.github(activity.ISSUES,data=post)
        print(item["html_url"],flush=True)
        print(quest.wait_for(item["number"],post["title"].split()[-1],180))


if __name__=="__main__":
    main()

"""SNR Quest identities. Reads use gh. Only --publish creates a public Issue."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import board
import quest
from identity import actor, payload, PERMISSIONS


def reproduce(result,records=()):
    obj=result["candidate"]
    task=obj["task"]
    if task in ("crb-design-v2","nf-design-v2"):
        import design_loss
        result_v2=design_loss.evaluate(obj)
        design_loss.cross_check(obj,result_v2)
        value=result_v2["value"]
        data=design_loss.payload(obj)
    elif task=="del16-w68-v1":
        import branches
        value=branches.region().check(obj)
        data=branches.payload(obj)
    elif task in ("ris-300-v1","airy-128-v1","error-sensing-v2","window-energy-v1"):
        import airy,ris,sensing,window_energy
        lab=window_energy if task==window_energy.TASK else sensing if task==sensing.TASK else airy if task==airy.TASK else ris
        value=lab.challenge(obj)["value"]
        data=lab.payload(obj)
    elif task=="senf-lobes-v1":
        import senf_data, sidelobes
        senf_data.prepare()
        value=sidelobes.evaluate(obj)["value"]
        data=sidelobes.payload(obj)
    elif task=="nf-assumptions-v1":
        import assumptions
        value=assumptions.score(obj)
        assumptions.cross_check(obj)
        data=assumptions.payload(obj)
    elif task=="crb-array-v1":
        import crb
        value=crb.score(obj)
        data=crb.payload(obj)
    elif task=="sim-rs-v1":
        import diffraction
        value=diffraction.verify(obj)["ppm"]
        data=diffraction.payload(obj)
    else:
        entry=board.check_entry("check_local.json",obj)
        value=(round(entry["mu_worst"]*10**10) if task==board.PILOT
               else entry[board.research.TASKS[task][1]])
        data=board.issue_payload(obj)
    digest=data["title"].split()[-1]
    if (digest,value,task)!=(result["digest"],result["value"],result["task"]):
        raise ValueError("Result changed or failed to reproduce")
    return dict(issue=result["issue"],digest=digest,value=value)


def run(args):
    uid,login=actor(quest.github("user"))
    index=quest.registry()
    role=index.users.get(uid,{}).get("role","researcher")
    info=dict(user=login,id=uid,role=role)
    if args.action=="whoami":
        return dict(info,permissions=PERMISSIONS[role],can_decide_roles=index.can(uid,"decide_role"),
                    agents=[x for x in index.agents.values() if x["owner_id"]==uid],
                    invites=[x for x in index.invites.values() if x["subject"]==uid],
                    requests=[x for x in index.requests.values() if x["owner_id"]==uid])
    if args.action=="verify":
        book=quest.public("accounts.json")
        result=next((x for x in book["results"] if x["issue"]==args.issue),None)
        if book["repo"]!=quest.REPO or not result:
            raise ValueError("No verified Issue with that number on the current board")
        data=reproduce(result,book["results"])
        if result["task"] in ("ris-300-v1","airy-128-v1","error-sensing-v2","window-energy-v1"):
            import airy,ris,sensing,window_energy
            lab=window_energy if result["task"]==window_energy.TASK else sensing if result["task"]==sensing.TASK else airy if result["task"]==airy.TASK else ris
            live=lab.ledger(index.submissions)[1].get(str(args.issue),{})
            if live.get("status")!="verified" or live.get("digest")!=data["digest"]:
                raise ValueError("Challenge changed. Wait for a fresh build.")
        target=next((x for x in index.submissions if x["number"]==args.issue),None)
        if (not target or actor(target["user"])[0]!=result["owner_id"]
                or target["title"].split()[-1]!=data["digest"]
                or json.loads(target["body"])!=result["candidate"]):
            raise ValueError("Live submission changed. Wait for the next build.")
        if result["owner_id"]==uid:
            if args.publish:
                raise ValueError("Your own submission is ineligible for independent verification")
            return dict(info,status="self_check",**data)
        if any(x["owner_id"]==uid for x in result["verifications"]):
            return dict(info,status="already_verified",**data)
        post=payload("verify",data)
    else:
        action="agent" if args.action=="register" else "request"
        data=dict(name=args.name,model=args.model) if action=="agent" else dict(role=args.role)
        post=payload(action,data)
        number=max(index.by_number,default=0)+1
        index.users.setdefault(uid,info.copy())
        status=index.apply(number,uid,action,data)
        if status not in ("registered","pending"):
            return dict(info,status=status)
    if not args.publish:
        return dict(info,status="preview",public_issue=post)
    item=quest.github(quest.ISSUES,data=post)
    return dict(info,status="submitted",issue=f"https://github.com/{quest.REPO}/issues/{item['number']}")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    cmds=parser.add_subparsers(dest="action",required=True)
    cmds.add_parser("whoami")
    add=cmds.add_parser("register")
    add.add_argument("--name",required=True)
    add.add_argument("--model",required=True)
    request=cmds.add_parser("request")
    request.add_argument("role",choices=["maintainer"])
    check=cmds.add_parser("verify")
    check.add_argument("issue",type=int)
    for cmd in (add,request,check):
        cmd.add_argument("--publish",action="store_true",help="Publish a public Issue from your logged-in GitHub account")
    try:
        print(json.dumps(run(parser.parse_args()),indent=2))
    except (OSError,KeyError,ValueError,RecursionError) as error:
        raise SystemExit(str(error)) from None


if __name__=="__main__":
    main()

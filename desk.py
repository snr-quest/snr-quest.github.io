"""Static verified scores and a separate, non-scoring activity snapshot."""
from datetime import datetime, timezone

from activity import decode, HUB, INTERVAL, REPO, TTL
from catalog import CATALOG
from research import TASKS

AWARDS = {"practice":5, "match":25, "improve":100}


def summarize(boards, comments=(),region=None,audits=None):
    """Read only scored, de-duplicated boards. The first row for each user is their best."""
    people, problems = {}, []
    def contributor(row):
        uid = row.get("owner_id")
        key = uid if uid is not None else row["user"]
        person = people.setdefault(key,dict(owner_id=uid,user=row["user"],points=0,results=0,awards=[]))
        if "issue" in row:
            person["user"]=row["user"]
        return key,person
    for task, board in boards.items():
        meta = CATALOG[task]
        research = task in TASKS
        if research:
            _,metric,sign,reference,target = TASKS[task]
        else:
            metric,sign,reference,target = "mu_worst",-1,board["baseline"]["mu_worst"],0.5411472162
        entries = [r for r in board["entries"] if not r["example"]]
        best = entries[0][metric] if entries else None
        awarded = set()
        for row in entries:
            key,person = contributor(row)
            person["results"] += 1
            if key in awarded:
                continue
            awarded.add(key)
            tier = ("improve" if sign*(row[metric]-reference)>0 else "match") if research else "practice"
            amount = AWARDS[tier]
            person["points"] += amount
            if "issue" in row:
                source = f"issues/{row['issue']}"
            else:
                source = "blob/main/submissions/"+row["file"]
            person["awards"].append(dict(task=task,points=amount,tier=tier,value=row[metric],source=source))
        problems.append(dict(task=task,title=meta["title"],symbol=meta["symbol"],metric=metric,
                             theme=meta["theme"],sign=sign,reference=reference,best=best,target=target,
                             reached=best is not None and sign*(best-target)>=0,
                             entries=len(entries),participants=len(awarded),
                             lead=entries[0]["user"] if entries else None))
    branch_count=0
    if region:
        by_user={}
        for row in region["cases"]:
            for event in row["history"]:
                branch_count+=1
                key,_=contributor(event)
                by_user.setdefault(key,[]).append((row["id"],event))
        for key,credits in by_user.items():
            person=people[key]
            person["results"]+=len(credits)
            # Cap routine branch credit across the whole pilot. A decisive result supersedes it.
            amount=min(5,len({n for n,event in credits}))
            chosen=next(((n,e) for n,e in credits if e["outcome"]!="open"),None)
            if chosen:
                amount=20
            person["points"]+=amount
            person["awards"].append(dict(task="del16-v1",points=amount,tier="branch",
                branch=(chosen or credits[0])[0],value=len(credits),
                sources=[dict(branch=n,issue=e["issue"]) for n,e in credits]))
    audits = audits or []
    improvements = sum(len(track["history"]) for track in audits)
    contributions = {}
    for track in audits:
        for record in track["history"]:
            key,_=contributor(record)
            contributions.setdefault(key, []).append(
                dict(id="L"+str(track["layer"]),issue=record["issue"],ppm=record["ppm"]))
    for key, credits in contributions.items():
        person=people[key]
        amount=min(25,5*len({s["id"] for s in credits}))
        person["points"]+=amount
        person["results"]+=len(credits)
        person["awards"].append(dict(task="sim-rs-v1",points=amount,tier="audit",
                                       value=len(credits),sources=credits))
    ranking = sorted(people.values(),key=lambda p:(-p["points"],p["user"]))
    for i, person in enumerate(ranking):
        person["rank"] = ranking[i-1]["rank"] if i and ranking[i-1]["points"]==person["points"] else i+1
    history = [r for item in comments if (r:=decode(item))]
    history.sort(key=lambda r:(-r["updated"],-r["id"]))
    return dict(repo=boards["pilot64-v1"]["repo"],hub=HUB,ttl=TTL,heartbeat=INTERVAL,
                snapshot=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
                problems=problems,ranking=ranking,awards=AWARDS,
                activity=history[:100],total=sum(p["entries"] for p in problems)+branch_count+improvements,
                audit=dict(task="sim-rs-v1",title=["SIM 反例搜索","SIM reversal search"],entries=improvements,
                           participants=len(contributions),tracks=sum(bool(r["history"]) for r in audits),total=9),
                branch_results=branch_count,
                comments_url=f"https://api.github.com/repos/{REPO}/issues/comments?sort=updated&direction=desc&per_page=100")

"""Static verified scores and a separate, non-scoring activity snapshot."""
from datetime import datetime, timezone

from activity import decode, HUB, INTERVAL, REPO, TTL
from catalog import CATALOG
from research import TASKS

AWARDS = {"practice":5, "match":25, "improve":100}


def summarize(boards, comments=()):
    """Read only scored, de-duplicated boards. The first row for each user is their best."""
    people, problems = {}, []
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
            login = row["user"]
            person = people.setdefault(login,dict(user=login,points=0,results=0,awards=[]))
            person["results"] += 1
            if login in awarded:
                continue
            awarded.add(login)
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
    ranking = sorted(people.values(),key=lambda p:(-p["points"],p["user"]))
    for i, person in enumerate(ranking):
        person["rank"] = ranking[i-1]["rank"] if i and ranking[i-1]["points"]==person["points"] else i+1
    history = [r for item in comments if (r:=decode(item))]
    history.sort(key=lambda r:(-r["updated"],-r["id"]))
    return dict(repo=boards["pilot64-v1"]["repo"],hub=HUB,ttl=TTL,heartbeat=INTERVAL,
                snapshot=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
                problems=problems,ranking=ranking,awards=AWARDS,
                activity=history[:100],total=sum(p["entries"] for p in problems),
                comments_url=f"https://api.github.com/repos/{REPO}/issues/comments?sort=updated&direction=desc&per_page=100")

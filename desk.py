"""Static verified scores and a separate, non-scoring activity snapshot."""
from datetime import datetime, timezone

from activity import decode, HUB, INTERVAL, REPO, TTL
from catalog import CATALOG
from research import TASKS

from proof_projects import TASKS as LEMMAS, PRACTICE

AWARDS = {"original":100, "reuse":10, "warmup":5}
REUSE_LIMIT = 3
LEVEL_POINTS = {1:20, 2:50, 3:100}


def original_points(key):
    return 0 if key in PRACTICE else LEVEL_POINTS[LEMMAS[key]["level"]]


def summarize(boards, comments=(),region=None,audits=None,proofs=None,certs=None,transfers=None,tree_proofs=None):
    """Replay eligible originals, direct proof reuse and the OFDM warmup."""
    people, problems = {}, []
    def owner(row):
        return row.get("owner_id") or row["user"]

    def award(row,tier,amount,**fields):
        uid=row.get("owner_id")
        person=people.setdefault(owner(row),dict(owner_id=uid,user=row["user"],
            points=0,results=0,breakdown=dict.fromkeys(AWARDS,0),awards=[]))
        if row.get("issue") is not None:
            person["user"]=row["user"]
        person["points"]+=amount
        person["breakdown"][tier]+=amount
        person["results"]+=int(tier!="reuse")
        if row.get("issue") is not None:
            source="issues/"+str(row["issue"])
        elif row.get("pr") is not None:
            source="pull/"+str(row["pr"])
        elif row.get("package_path"):
            source="tree/main/"+row["package_path"]
        else:
            source="blob/main/submissions/"+row["file"]
        person["awards"].append(dict(tier=tier,points=amount,source=source,**fields))

    for task, board in boards.items():
        meta = CATALOG[task]
        research = task in TASKS
        if research:
            _,metric,sign,reference,target = TASKS[task]
        else:
            metric,sign,reference,target = "mu_worst",-1,board["baseline"]["mu_worst"],0.5411472162
        entries = [r for r in board["entries"] if not r["example"]]
        best = entries[0][metric] if entries else None
        eligible=[r for r in entries if sign*(r[metric]-target)>=0]
        if research and eligible:
            # Issue order, never metric order. Files without Issue IDs follow in path order.
            first=min(eligible,key=lambda r:(r.get("issue",float("inf")),r.get("file","")))
            award(first,"original",AWARDS["original"],task=task,value=first[metric])
        elif not research:
            seen=set()
            for row in eligible:
                if owner(row) not in seen:
                    award(row,"warmup",AWARDS["warmup"],task=task,value=row[metric])
                    seen.add(owner(row))
        problems.append(dict(task=task,title=meta["title"],symbol=meta["symbol"],metric=metric,
                             theme=meta["theme"],sign=sign,reference=reference,best=best,target=target,
                             reached=bool(eligible),entries=len(entries),participants=len({owner(r) for r in entries}),
                             lead=entries[0]["user"] if entries else None))
    # Only checker-produced first solutions can be endpoints. "related" alone is never evidence.
    winners={k:r for k,r in (proofs or {}).items() if k in LEMMAS and r["status"]=="verified"}
    counted={}
    for key,row in sorted(winners.items(),key=lambda pair:pair[1]["issue"]):
        # Practice keeps attribution. Only a scored downstream proof opens a reuse pool.
        if not original_points(key):
            continue
        award(row,"original",original_points(key),task=row["task"],lemma=key)
        by_author={}
        for dep in sorted(set(row.get("uses",()))):
            prev=winners.get(dep)
            if not prev or dep not in LEMMAS[key]["related"] or prev["issue"]>=row["issue"]:
                continue
            uid=prev.get("owner_id")
            if not uid or not row.get("owner_id") or uid==row["owner_id"]:
                continue
            if owner(row) in counted.get(dep,set()) or len(counted.get(dep,()))>=REUSE_LIMIT:
                continue
            by_author.setdefault(uid,[]).append(dep)
        if not by_author:
            continue
        # One pool per downstream result. Split in hundredths without exceeding ten.
        base,extra=divmod(AWARDS["reuse"]*100,len(by_author))
        for index,uid in enumerate(sorted(by_author)):
            deps=by_author[uid]
            for dep in deps:
                counted.setdefault(dep,set()).add(owner(row))
            upstream=winners[deps[0]]
            amount=(base+int(index<extra))/100
            award(upstream,"reuse",amount,task=row["task"],lemma=key,upstream=deps,
                  upstream_issues=[winners[d]["issue"] for d in deps],downstream=row["issue"])
    if transfers:
        from library import GOALS, PROJECT
        for key,row in sorted(transfers.items(),key=lambda t:t[1]["issue"]):
            c=(certs or {}).get(row["source"])
            if (not c or not c["eligible"] or c["goal"]!=key or c["sha256"]!=row["sha256"]
                    or c["issue"]>=row["issue"] or row["status"]!="verified" or row["task"]!=PROJECT):
                raise ValueError("Unverified certificate transfer")
            pts=GOALS[key]["points"]
            if not pts:
                continue
            award(row,"original",pts,task=PROJECT,lemma=key,certificate=c["sha256"])
            # Each fixed goal consumes exactly one source. Reuse only follows a new first proof.
            authors=counted.setdefault(c["sha256"],set())
            if owner(c)==owner(row) or owner(row) in authors or len(authors)>=REUSE_LIMIT:
                continue
            authors.add(owner(row))
            award(c,"reuse",AWARDS["reuse"],task=PROJECT,lemma=key,certificate=c["sha256"],
                  upstream=[c["project"]+" "+c["candidate"]["case"]],
                  upstream_issues=[c["issue"]],downstream=row["issue"])
    if tree_proofs:
        import tree_proofs as tp
        for key, row in sorted(tree_proofs.items(), key=lambda t: (t[1]["issue"] if t[1].get("issue") is not None else float("inf"), t[0])):
            if key not in tp.TARGETS or row.get("status") != "verified" or row.get("task") != tp.PROJECT:
                raise ValueError("Unverified Research Tree proof")
            pts = tp.POINTS[key]
            if pts:
                award(row, "original", pts, task=tp.PROJECT, lemma=key)
    branch_count=sum(len(r["history"]) for r in region["cases"]) if region else 0
    audits=audits or []
    improvements=sum(len(track["history"]) for track in audits)
    contributions={owner(record) for track in audits for record in track["history"]}
    for person in people.values():
        person["points"]=round(person["points"],2)
        person["breakdown"]["reuse"]=round(person["breakdown"]["reuse"],2)
    ranking = sorted(people.values(),key=lambda p:(-p["points"],p["user"]))
    for i, person in enumerate(ranking):
        person["rank"] = ranking[i-1]["rank"] if i and ranking[i-1]["points"]==person["points"] else i+1
    history = [r for item in comments if (r:=decode(item))]
    history.sort(key=lambda r:(-r["updated"],-r["id"]))
    return dict(repo=boards["pilot64-v1"]["repo"],hub=HUB,ttl=TTL,heartbeat=INTERVAL,
                snapshot=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
                problems=problems,ranking=ranking,awards=AWARDS,scoring_version=3,reuse_limit=REUSE_LIMIT,
                activity=history[:100],total=sum(p["entries"] for p in problems)+branch_count+improvements,
                audit=dict(task="sim-rs-v1",title=["SIM 反例搜索","SIM reversal search"],entries=improvements,
                           participants=len(contributions),tracks=sum(bool(r["history"]) for r in audits),total=9),
                branch_results=branch_count,
                comments_url=f"https://api.github.com/repos/{REPO}/issues/comments?sort=updated&direction=desc&per_page=100")

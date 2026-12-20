"""Issue order, ownership, attestation and duplicate checks shared by paired audits."""
import json

from identity import actor
from score import read_object


def pending(records):
    done = {r["candidate"]["issue"] for r in records if r["role"]=="defender"}
    return [r for r in records if r["role"]=="challenger" and r["issue"] not in done]


def ledger(items,PREFIX,TASK,payload,parent_of,evaluate,improved):
    records,receipts = [],{}
    for item in sorted(items,key=lambda r:r["number"]):
        if not item["title"].startswith(PREFIX):
            continue
        n = item["number"]
        rec = receipts[str(n)] = dict(status="invalid")
        try:
            uid,user = actor(item["user"])
            raw = item.get("body")
            if type(raw) is not str or len(raw.encode("utf8"))>1024:
                continue
            x = json.loads(raw,object_pairs_hook=read_object)
            if payload(x)["title"]!=item["title"]:
                continue
            rec.update(task=TASK,case=x["case"],role=x["role"],owner_id=uid,
                       agent=item.get("agent"),digest=item["title"].split()[-1])
            if x["role"]=="defender":
                try:
                    parent = parent_of(x,records)
                except ValueError:
                    rec.update(status="stale")
                    continue
                if uid==parent["owner_id"]:
                    rec.update(status="self_review")
                    continue
                if parent not in pending(records):
                    rec.update(status="duplicate")
                    continue
            result = evaluate(x,records)
            if x["role"]=="challenger" and not improved(x,result,records):
                rec.update(status="not_improved")
                continue
        except (ValueError,RecursionError,OverflowError):
            continue
        rec.update(status="verified",value=result["value"])
        records.append(dict(result,**dict(rec,issue=n,user=user,candidate=x)))
    return records,receipts

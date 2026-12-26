"""Validate open challenges in issue order. The signal library can retain independently replayed non-records."""
import json

from identity import actor
from score import read_object


def ranked(rows):
    return [r for r in rows if r.get("record",True)]


def ledger(items,PREFIX,TASK,payload,challenge,improved,*,library_replay=None):
    from signal_lanes import LANES,qualifies
    indexed=set()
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
            lane=library_replay and x["case"] in LANES
            if lane and rec["digest"] in indexed:
                rec.update(status="not_improved")
                continue
            result = challenge(x)
            record=improved(x,result,records)
            if not record:
                if not lane or not qualifies(x["case"],result):
                    rec.update(status="not_improved")
                    continue
                # improved() short-circuits for non-records. Never skip the independent check.
                library_replay(x)
            if lane:
                indexed.add(rec["digest"])
                rec.update(record=record,library_eligible=qualifies(x["case"],result))
        except (ValueError,RecursionError,OverflowError):
            continue
        rec.update(status="verified",value=result["value"])
        records.append(dict(result,**dict(rec,issue=n,user=user,candidate=x)))
    return records,receipts

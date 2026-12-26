"""Shared inputs for the single FL-003 transfer goal, independent of board ranking."""
LANES={
    "B09":dict(project="SP-001",loss="sample-rmse",num=3,den=5),
    "E99R":dict(project="SP-002",loss="whole-line-l2/sqrt61",num=3,den=4),
}


def bounds(case,score):
    if case=="B09" and score["samples"]==61:
        return score["lower"],score["upper"]
    if case=="E99R" and score["energy"]>=990000:
        return score["half"],score["rhs"]
    raise ValueError("Expected a 61-sample B09 or 99% E99R certificate")


def qualifies(case,score):
    if case not in LANES:
        return False
    half,rhs=bounds(case,score)
    spec=LANES[case]
    return half>rhs>0 and (spec["den"]-spec["num"])*half>spec["den"]*rhs

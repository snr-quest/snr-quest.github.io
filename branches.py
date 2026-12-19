"""Finite, disjoint del16 subproblems. No trust in user scores, branch masks or authors."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import hashlib
import json
import re
import random

from research import load_submission, evaluate, erase_bit, require, read_object
from identity import actor

ROOT=Path(__file__).resolve().parent
TASK="del16-v1"
VERSION="del16-w68-v1"
PREFIX="SNR Branch | "
LIMIT=32768
COUNT=1140
TARGET=227
PAIRS=tuple(combinations(range(16),2))


def outputs(x):
    return {erase_bit(erase_bit(x,j),i) for i,j in PAIRS}


def indexes(mask):
    while mask:
        b=mask & -mask
        yield b.bit_length()-1
        mask ^= b


def subsets(outer, edges, taken=()):
    yield taken
    for j,x in enumerate(outer):
        yield from subsets([u for u in outer[j+1:] if not edges[x]>>u&1],edges,taken+(x,))


class Region:
    def __init__(self):
        ref=evaluate(load_submission(ROOT/"problems"/TASK/"reference.json"))["words"]
        self.fingerprint=hashlib.sha256(b"".join(x.to_bytes(2,"little") for x in ref)).hexdigest()
        require(self.fingerprint=="8d6bbb2c5bbb0098588e5c1a7cfe6264b598b2a3ca9b143df019defdb11c2719",
                "Reference changed. Use a new branch version.")
        self.frozen=[x for x in ref if not 6<=x.bit_count()<=8]
        used=set().union(*(outputs(x) for x in self.frozen))
        desc=[]
        self.pool=[]
        slots={}
        for x in range(65536):
            # Reject conflicts early. Include new words of ANY weight.
            ds=set()
            for i,j in PAIRS:
                y=erase_bit(erase_bit(x,j),i)
                if y in used:
                    break
                ds.add(y)
            else:
                flag=1<<len(self.pool)
                self.pool.append(x)
                desc.append(ds)
                for y in ds:
                    slots[y]=slots.get(y,0)|flag
        self.index={x:i for i,x in enumerate(self.pool)}
        self.edges=[]
        for ds in desc:
            row=0
            for y in ds:
                row |= slots[y]
            self.edges.append(row)
        self.outer=[i for i,x in enumerate(self.pool) if not 6<=x.bit_count()<=8]
        self.inside=((1<<len(self.pool))-1)^sum(1<<i for i in self.outer)
        self.reference=sum(1<<self.index[x] for x in ref if x in self.index)
        self.cases=[]
        for choice in subsets(self.outer,self.edges):
            mask=self.inside
            for i in choice:
                mask &= ~self.edges[i]
            self.cases.append((mask.bit_count(),[self.pool[i] for i in choice],mask))
        self.cases.sort()
        require((len(self.frozen),len(self.pool),len(self.outer),len(self.cases))==(127,3746,16,COUNT),
                "Unexpected problem dimensions")

    def case(self,number):
        require(type(number) is int and 1<=number<=COUNT,"Invalid branch")
        return self.cases[number-1]

    def words(self,mask):
        return [self.pool[i] for i in indexes(mask)]

    def spec(self,number):
        _,take,mask=self.case(number)
        return dict(task=VERSION,branch=number,fixed=self.frozen+take,remaining=self.words(mask),
                    need=TARGET-len(self.frozen)-len(take))

    def pack(self,mask,order,keep=0):
        chosen=keep
        for i in indexes(keep):
            mask &= ~self.edges[i]
        for i in order:
            if mask>>i&1:
                chosen |= 1<<i
                mask &= ~self.edges[i]
        return self.words(chosen)

    def cover(self,mask,offset=0):
        # Each group is a clique in the conflict graph. Each can hold at most one word.
        groups=[]
        while mask:
            available=mask
            group=[]
            while available:
                sub=(available>>offset) if offset else 0
                if sub:
                    i=offset+(sub & -sub).bit_length()-1
                else:
                    i=(available & -available).bit_length()-1
                group.append(self.pool[i])
                mask ^= 1<<i
                available &= self.edges[i]&mask
            groups.append(group)
        return groups

    def baseline(self,number):
        _,_,mask=self.case(number)
        remain=mask
        chosen=mask&self.reference
        for i in indexes(chosen):
            remain &= ~self.edges[i]
        while remain:
            i=(remain&-remain).bit_length()-1
            chosen |= 1<<i
            remain &= ~self.edges[i]
        return self.words(chosen), self.cover(mask)

    def compact(self,groups):
        # Reuse a verified partition. Empty a small group only if every member
        # fits elsewhere, including conflicts with members moved in this step.
        buckets=[list(g) for g in sorted(groups,key=len,reverse=True)]
        fits=[]
        for group in buckets:
            shared=-1
            for x in group:
                shared &= self.edges[self.index[x]]
            fits.append(shared)
        for j in reversed(range(len(buckets))):
            if len(buckets[j])>10:
                continue
            proposed={}
            for x in buckets[j]:
                bit=1<<self.index[x]
                dest=next((i for i in range(j) if fits[i]&bit),None)
                if dest is None:
                    break
                proposed[x]=dest
            else:
                # Words moving together were already in a clique.
                for x,dest in proposed.items():
                    buckets[dest].append(x)
                    fits[dest] &= self.edges[self.index[x]]
                buckets[j]=[]
        return [g for g in buckets if g]

    def check(self,obj):
        require(type(obj) is dict and set(obj)=={"task","branch","kind","data"}
                and obj["task"]==VERSION, "Unexpected fields or task version")
        _,take,mask=self.case(obj["branch"])
        data=obj["data"]
        require(type(data) is list and 1<=len(data)<=mask.bit_count(),"Invalid witness length")
        def member(w):
            require(type(w) is int and w in self.index and (mask>>self.index[w])&1,
                    "Word outside branch or already used")
            return self.index[w]
        if obj["kind"]=="pack":
            for w in data:
                member(w)
            evaluate(dict(task=TASK,words=self.frozen+take+data))
        else:
            require(obj["kind"]=="cover","Expected pack or cover")
            for group in data:
                require(type(group) is list and group,"Empty or malformed group")
                valid=mask
                for w in group:
                    i=member(w)
                    require(valid>>i&1,"Group has two compatible words")
                    mask ^= 1<<i
                    valid &= self.edges[i]&mask
            require(mask==0,"Incomplete cover")
        return len(data)

    def search(self,number,kind,seed,trials,progress=None,initial=None):
        _,_,mask=self.case(number)
        rnd=random.Random(seed)
        pack,cover=self.baseline(number)
        best=initial or (pack if kind=="pack" else cover)
        ids=list(indexes(mask))
        # Keep some of the previous packing, then greedily refill. Try cyclic clique orders.
        for i in range(trials):
            if kind=="pack":
                keep=sum(1<<self.index[w] for w in best if rnd.randrange(100)<(92 if i%2 else 75))
                rnd.shuffle(ids)
                if i%3==0:
                    ids.sort(key=lambda j:(mask&self.edges[j]).bit_count())
                candidate=self.pack(mask,ids,keep)
                if len(candidate)>len(best):
                    best=candidate
            else:
                candidate=self.cover(mask,rnd.choice(ids))
                if len(candidate)<len(best):
                    best=candidate
            if progress:
                progress(i+1)
        if kind=="cover":
            best=min((self.compact(best),self.compact(initial or cover)),key=len)
        return dict(task=VERSION,branch=number,kind=kind,data=best)


@lru_cache(maxsize=1)
def region():
    return Region()


@lru_cache(maxsize=1)
def initial_bounds():
    return tuple(tuple(map(len,region().baseline(i))) for i in range(1,COUNT+1))


def status(row):
    if row["low"]>=row["need"]:
        return "reached"
    if row["high"]<row["need"]:
        return "excluded"
    return "open"


def payload(obj):
    raw=json.dumps(obj,sort_keys=True,separators=(",",":"),ensure_ascii=True)
    require(len(raw)<=LIMIT,"Certificate too large")
    digest=hashlib.sha256(raw.encode("ascii")).hexdigest()[:20]
    return dict(title=PREFIX+VERSION+" | "+digest,body=raw)


def ledger(issues=()):
    r=region()
    rows=[]
    for number,(low,high) in enumerate(initial_bounds(),1):
        size,take,_=r.case(number)
        rows.append(dict(id=number,size=size,take=take,need=TARGET-len(r.frozen)-len(take),
                         low=low,high=high,base=[low,high],history=[]))
    receipts={}
    winners={}
    for item in sorted(issues,key=lambda issue:issue["number"]):
        title=item.get("title") or ""
        if "pull_request" in item or item.get("state")!="open" or not title.startswith(PREFIX):
            continue
        n=item["number"]
        if type(n) is not int or n<=0 or str(n) in receipts:
            continue
        receipt=receipts[str(n)]={"status":"invalid"}
        try:
            raw=item.get("body") or ""
            uid,user=actor(item.get("user"))
            if type(raw) is not str or len(raw.encode("utf8"))>LIMIT:
                continue
            obj=json.loads(raw,object_pairs_hook=read_object)
            require(payload(obj)["title"]==title,"Fingerprint mismatch")
            value=r.check(obj)
        except (ValueError,RecursionError,OverflowError):
            continue
        kind=obj["kind"]
        row=rows[obj["branch"]-1]
        receipt.update(task=VERSION,branch=row["id"],digest=title.split()[-1],kind=kind,value=value)
        if status(row)!="open":
            receipt["status"]="settled"
            continue
        key="low" if kind=="pack" else "high"
        if (value<=row[key] if kind=="pack" else value>=row[key]):
            receipt["status"]="no_improvement"
            continue
        before=row[key]
        row[key]=value
        receipt["status"]="verified"
        row["history"].append(dict(issue=n,user=user,owner_id=uid,agent=item.get("agent"),kind=kind,before=before,value=value,
                                   digest=receipt["digest"],outcome=status(row)))
        winners[row["id"],kind]=obj
    for row in rows:
        row["state"]=status(row)
    return dict(task=VERSION,reference=r.fingerprint,fixed=len(r.frozen),available=len(r.pool),
                outer=[r.pool[i] for i in r.outer],cases=rows),receipts,winners

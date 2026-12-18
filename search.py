"""Small, bounded starting searches. The official scorer always rechecks the result."""
import cmath
from itertools import combinations
from math import pi
from random import Random

from board import PILOT, identity
from research import erase_bit


def pilots(start, rng, trials):
    tones = [i for i in range(-26,27) if i]
    phase = {k: [cmath.exp(2j*pi*k*d/64) for d in range(1,16)] for k in tones}

    def merit(p):
        cols = [phase[k] for k in p]
        v = [sum(c) for c in zip(*cols)]
        worst = max(abs(a-b) for c in cols for a,b in zip(c,v))/7
        return round(worst,10), round(max(map(abs,v))/8,10)

    cur = start["pilots"]
    loss = merit(cur)
    for i in trials:
        if i % 300 == 299:
            cur = sorted(rng.sample(tones,8))
            loss = merit(cur)
        old = rng.sample(cur,1 if rng.random()<.82 else 2)
        new = rng.sample([x for x in tones if x not in cur],len(old))
        p = sorted((set(cur)-set(old)) | set(new))
        value = merit(p)
        yield value, p
        if value < loss:
            cur, loss = p,value


def arrays(start, rng, trials):
    # Search a fixed larger aperture. The packed difference set makes it cheap
    # to count missing distances without claiming that a near miss is valid.
    seed = start["marks"]
    span = seed[-1]
    if span <= 251:
        seed = [*seed[:-1],252]
    span = seed[-1]
    def missing(a):
        bits = sum(1<<i for i in a)
        covered = 0
        for i in a:
            covered |= bits>>i
        return span + 1 - covered.bit_count()
    cur, gaps = seed, missing(seed)
    for i in trials:
        if i % 1000 == 999:
            cur, gaps = seed, missing(seed)
        k = rng.choice(cur[1:-1])
        x = rng.randrange(1,span)
        while x in cur:
            x = rng.randrange(1,span)
        marks = sorted((set(cur)-{k})|{x})
        n = missing(marks)
        yield (n,-span),marks
        if n<=gaps or (n==gaps+1 and rng.random()<.025):
            cur, gaps = marks,n


def sequences(start, rng, trials):
    bits = int(start["sequence"],2)
    def energy(x):
        return sum((n-2*(((x>>(451-n))^x)&((1<<n)-1)).bit_count())**2 for n in range(1,451))
    cur, loss = bits, energy(bits)
    for i in trials:
        if i%1000==999:
            cur = bits
            for j in rng.sample(range(225),6):
                cur ^= (1<<j)|(1<<(450-j))
            loss = energy(cur)
        x = cur
        paired = rng.random()<.65
        for j in rng.sample(range(226 if paired else 451),rng.choice((1,1,2,3,5))):
            x ^= (1<<j)|(1<<(450-j)) if paired else 1<<j
        value = energy(x)
        yield (value,), f"{x:0451b}"
        if value<=loss or (value-loss<=400 and rng.random()<.05):
            cur,loss=x,value


def codes(start, rng, trials):
    def outputs(w):
        return {erase_bit(erase_bit(w,b),a) for a,b in combinations(range(16),2)}
    cur = set(start["words"])
    owners = {y:w for w in cur for y in outputs(w)}
    for _ in trials:
        x = rng.randrange(65536)
        if x in cur:
            continue
        hits = set()
        for y in outputs(x):
            if y in owners:
                hits.add(owners[y])
                if len(hits)>1:
                    break
        if len(hits)>1:
            continue
        if hits:
            old = hits.pop()
            cur.remove(old)
            for y in outputs(old):
                del owners[y]
        cur.add(x)
        for y in outputs(x):
            owners[y]=x
        yield (-len(cur),), sorted(cur)


SEARCH = {PILOT: ("pilots",pilots), "array27-v1": ("marks",arrays),
          "labs451-v1": ("sequence",sequences), "del16-v1": ("words",codes)}


def steps(trials, progress):
    for i in range(trials):
        yield i
        if progress:
            progress(i+1)


def solve(task, start, known, seed, trials, progress=None):
    field, method = SEARCH[task]
    best = candidate = None
    for rank, value in method(start,Random(seed),steps(trials,progress)):
        if best is not None and rank>=best:
            continue
        obj = {"task":task,field:value}
        if identity(obj) not in known:
            best,candidate=rank,obj
    return candidate

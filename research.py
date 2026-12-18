"""Verify a research candidate with two implementations, using Python 3.10+."""
import argparse
import json
from itertools import combinations
from pathlib import Path

# task -> field, objective, sign (+1 maximizes), fixed reference, next target
TASKS = {
    "array27-v1": ("marks", "span", 1, 251, 252),
    "labs451-v1": ("sequence", "energy", -1, 12625, 12621),
    "del16-v1": ("words", "size", 1, 226, 227),
}


def require(test, reason):
    if not test:
        raise ValueError(reason)


def read_object(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "Duplicate JSON field")
    return obj


def load_submission(path):
    with Path(path).open("rb") as stream:
        raw = stream.read(4097)
    require(len(raw) <= 4096, "Expected at most 4096 bytes of UTF-8 JSON")
    return json.loads(raw.decode("utf-8-sig"), object_pairs_hook=read_object)


def validate(obj):
    require(type(obj) is dict and type(obj.get("task")) is str and obj["task"] in TASKS,
            "Unknown research task")
    field = TASKS[obj["task"]][0]
    require(set(obj) == {"task", field}, f"Only task and {field} are allowed")
    values = obj[field]
    if field == "sequence":
        require(type(values) is str and len(values) == 451 and set(values) <= {"0", "1"},
                "Use a string of exactly 451 zeroes and ones")
    else:
        limit = 351 if field == "marks" else 65535
        require(type(values) is list and values and
                all(type(n) is int and 0 <= n <= limit for n in values),
                f"Use a nonempty list of integers in [0,{limit}]")
        require(len(set(values)) == len(values), f"Duplicate value in {field}")
        values = sorted(values)
        if field == "marks":
            require(len(values) == 27 and values[0] == 0, "Need 27 positions starting at zero")
    return {"task": obj["task"], field: values}


def canonical(entry):
    """A hashable equivalence key for validated, normalized candidates."""
    task = entry["task"]
    if task == "array27-v1":
        a = entry["marks"]
        return task, min(tuple(a), tuple(a[-1]-k for k in reversed(a)))
    if task == "labs451-v1":
        bits = entry["sequence"]
        return task, min("".join(str(int(b) ^ flip ^ (alt & i)) for i, b in enumerate(s))
                         for s in (bits, bits[::-1]) for flip in (0, 1) for alt in (0, 1))
    a = entry["words"]
    rev = [int(f"{w:016b}"[::-1], 2) for w in a]
    return task, min(tuple(sorted(w ^ mask for w in words))
                     for words in (a, rev) for mask in (0, 65535))


def array(a):
    length = a[-1]
    lags = {y-x for x, y in combinations(a, 2)}
    holes = sorted(set(range(1, length+1)) - lags)
    require(not holes, f"Missing {len(holes)} distances, starting with {holes[:10]}")
    # Independent coverage check by shifts of the sensor bitmap.
    occupied = sum(1 << x for x in a)
    require(all(occupied & (occupied >> k) for k in range(1, length+1)), "Shift check failed")
    return dict(span=length, positive_lags=len(lags), redundancy=351/length)


def labs(bits):
    x = int(bits, 2)
    # Each disagreement changes a product from +1 to -1.
    corr = [451-k-2*(((x >> k) ^ x) & ((1 << (451-k))-1)).bit_count()
            for k in range(1, 451)]
    s = [2*int(b)-1 for b in bits]
    direct = [sum(a*b for a, b in zip(s, s[k:])) for k in range(1, 451)]
    require(corr == direct, "Direct product check failed")
    energy = sum(c*c for c in corr)
    peak = max(map(abs, corr))
    return dict(energy=energy, psl=peak,
                peak_shifts=[i for i, c in enumerate(corr, 1) if abs(c) == peak],
                merit=451**2/(2*energy))


def drop_one(s):
    return {s[:i]+s[i+1:] for i in range(len(s))}


def erase_bit(x, index):
    # index counts from the least significant bit, starting at zero.
    return ((x >> (index+1)) << index) | (x & ((1 << index)-1))


def deletion(words):
    seen = {}
    for word in words:
        # Drop the higher bit first, so that the lower index is unchanged.
        outputs = {erase_bit(erase_bit(word, hi), lo)
                   for lo, hi in combinations(range(16), 2)}
        via_strings = {int(z, 2) for y in drop_one(f"{word:016b}") for z in drop_one(y)}
        require(outputs == via_strings, "Two-step deletion check failed")
        for out in sorted(outputs):
            owner = seen.setdefault(out, word)
            require(owner == word, f"Words {owner} and {word} both yield {out:014b}")
    return dict(size=len(words), used_outputs=len(seen), deletion_cases=120*len(words))


SCORERS = {"marks": array, "sequence": labs, "words": deletion}


def evaluate(obj):
    data = validate(obj)
    field, metric, sign, reference, target = TASKS[data["task"]]
    result = SCORERS[field](data[field])
    return {**data, **result, "meets_reference": sign*(result[metric]-reference) >= 0,
            "beats_reference": sign*(result[metric]-target) >= 0}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("submission", nargs="+")
    args = parser.parse_args()
    for filename in args.submission:
        try:
            entry = evaluate(load_submission(filename))
            field = TASKS[entry["task"]][0]
            del entry[field]
            print(json.dumps(entry, ensure_ascii=True))
        except (ValueError, OSError, RecursionError) as error:
            parser.error(f"{filename}: {error}")

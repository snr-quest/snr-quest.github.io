"""Offline build and data-only PR checks for the SNR Quest catalog."""
import argparse
from decimal import Decimal
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from score import load_submission, read_object, score
from verify import verify
import research
from identity import Registry, actor, valid_id

PILOT = 'pilot64-v1'
REFERENCES = {task: research.evaluate(load_submission(ROOT / 'problems' / task / 'reference.json'))
              for task in research.TASKS}
for task, ref in REFERENCES.items():
    _, metric, _, value, _ = research.TASKS[task]
    if ref['task'] != task or ref[metric] != value:
        raise ValueError('Reference does not match ' + task)

BASE = score(load_submission(ROOT / "start64.json"))
EPS = Decimal("0.000001")
NAME = re.compile(r"([a-z0-9][a-z0-9-]{0,38})_([a-z0-9-]{1,32})\.json")
DEMO = "wjc1207_example.json"


def check_entry(name, obj, author=None):
    match = NAME.fullmatch(name)
    if not match or (author is not None and author.lower() != match[1]):
        raise ValueError("Use submissions/<your-lowercase-GitHub-login>_<short-tag>.json")
    if type(obj) is not dict or type(obj.get("task")) is not str:
        raise ValueError("Missing task identifier")
    if obj["task"] in REFERENCES:
        if name == DEMO:
            raise ValueError("Reserved project example filename")
        entry = research.evaluate(obj)
        if not entry["meets_reference"]:
            raise ValueError("Practice only. Match or beat the fixed reference to submit.")
        if research.canonical(entry) == research.canonical(REFERENCES[entry["task"]]):
            raise ValueError("Equivalent to the published reference.")
        return dict(entry, user=match[1], file=name, example=False)
    if obj["task"] != PILOT:
        raise ValueError("Unknown task version")
    entry = score(obj)
    verify(obj)
    if Decimal(str(entry["mu_worst"])) > Decimal(str(BASE["mu_worst"])) - EPS:
        raise ValueError("Try again locally. Required mu_worst <= 0.5411472162")
    entry["bonus"] = Decimal(str(entry["mu_full"])) <= Decimal(str(BASE["mu_full"])) + EPS
    entry["user"], entry["file"] = match[1], name
    entry["example"] = name == DEMO
    if entry["example"] and entry["pilots"] != [-26, -15, 1, 4, 10, 19, 23, 26]:
        raise ValueError("Reserved project example filename")
    return entry


def rank_key(row):
    task = row["task"]
    if task == PILOT:
        return task, row["mu_worst"], row["mu_full"], row["file"]
    _, metric, sign, _, _ = research.TASKS[task]
    return task, -sign*row[metric], row["file"]


def identity(row):
    if row["task"] == PILOT:
        return PILOT, tuple(row["pilots"])
    return research.canonical(row)


def leaderboard(entries):
    seen = set()
    rows = sorted(entries, key=rank_key)
    for row in rows:
        key = identity(row)
        if key in seen:
            raise ValueError("Equivalent candidate already on this board")
        seen.add(key)
    return rows


def issue_payload(obj):
    """The body contains only the normal data file. No chat text, method, or score."""
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    if len(raw) > 4096:
        raise ValueError("Candidate too large")
    digest = hashlib.sha256(raw.encode("ascii")).hexdigest()[:20]
    return {"title": f"SNR Quest | {obj['task']} | {digest}", "body": raw}


def with_issues(entries, issues):
    """Recompute the open inbox. Never reflect issue text or run contributor code."""
    rows = leaderboard(entries)
    seen = {identity(row) for row in rows}
    receipts = {}
    for item in sorted(issues, key=lambda issue: issue["number"]):
        if ("pull_request" in item or item.get("state") != "open" or
                not (item.get("title") or "").startswith("SNR Quest | ")):
            continue
        number = item["number"]
        if type(number) is not int or number < 1 or str(number) in receipts:
            continue
        receipt = receipts[str(number)] = {"status": "invalid"}
        body = item.get("body") or ""
        if type(body) is not str or len(body.encode("utf-8")) > 4096:
            continue
        try:
            uid,login = actor(item.get("user"))
            obj = json.loads(body, object_pairs_hook=read_object)
            if type(obj) is not dict or obj.get("task") not in (PILOT, *REFERENCES):
                continue
            if issue_payload(obj)["title"] != item["title"]:
                continue
            receipt["task"] = obj["task"]
            receipt["digest"] = item["title"].split()[-1]
            row = check_entry(f"{login}_issue-{number}.json", obj, login)
        except (ValueError, RecursionError):
            continue
        key = identity(row)
        if key in seen:
            receipt["status"] = "duplicate"
            continue
        seen.add(key)
        row.update(issue=number,owner_id=uid,agent=item.get("agent"))
        rows.append(row)
        value=round(row["mu_worst"]*10**10) if obj["task"]==PILOT else row[research.TASKS[obj["task"]][1]]
        receipt.update(status="verified",value=value)
    return leaderboard(rows), receipts


def file_entry(name,obj,author=None,expected_id=None):
    # Pull requests bind the file to GitHub's authenticated PR author before merge.
    if name==DEMO and author is None:
        return check_entry(name,obj)
    if type(obj) is not dict or not valid_id(obj.get("github_id")):
        raise ValueError("A contribution file requires a numeric github_id")
    clean=obj.copy()
    uid=clean.pop("github_id")
    if author is not None and (expected_id!=str(uid) or name==DEMO):
        raise ValueError("The github_id must match the signed-in PR author")
    return dict(check_entry(name,clean,author),owner_id=uid)


def accepted():
    entries = []
    source = ROOT / "submissions"
    if source.is_symlink():
        raise ValueError("Invalid submissions directory")
    for path in source.iterdir():
        if path.name == ".gitkeep":
            continue
        if path.is_symlink() or not path.is_file() or not NAME.fullmatch(path.name):
            raise ValueError("Unexpected file in submissions")
        entries.append(file_entry(path.name, load_submission(path)))
    return entries


def check_pr(proposed):
    # Read only Git objects from the proposed tree. Never import PR code or open PR paths.
    def git(repo, *args):
        return subprocess.check_output(["git", "-C", str(repo), *args])

    parent = git(proposed, "rev-parse", "HEAD^1").strip()
    if parent != git(ROOT, "rev-parse", "HEAD").strip():
        raise ValueError("The target branch moved. Update this pull request and re-run.")
    changes = git(proposed, "diff", "--name-status", "-z", "--no-renames", "HEAD^1", "HEAD")
    parts = changes.split(b"\0")
    if len(parts) != 3 or parts[0] != b"A" or not parts[1].startswith(b"submissions/"):
        raise ValueError("Only one new file in submissions/ may be added in this PR")
    name = parts[1][len(b"submissions/"):].decode("ascii")
    if not NAME.fullmatch(name):
        raise ValueError("Expected a lowercase login_tag.json file")
    rel = "submissions/" + name
    tree = git(proposed, "ls-tree", "-z", "HEAD", "--", rel)
    if not tree.startswith(b"100644 blob "):
        raise ValueError("Only regular non-executable files are accepted")
    obj = "HEAD:" + rel
    if int(git(proposed, "cat-file", "-s", obj)) > 4096:
        raise ValueError("Maximum size is 4096 bytes")
    data = git(proposed, "cat-file", "blob", obj)
    candidate = file_entry(name, json.loads(data.decode("utf-8-sig"), object_pairs_hook=read_object),
                           os.environ.get("PR_LOGIN", ""),os.environ.get("PR_USER_ID", ""))
    leaderboard(accepted() + [candidate])
    print("Validated data:", json.dumps(candidate, ensure_ascii=True))


def build(inbox=None, comments=None, lean=False, archive=None):
    issues = []
    if inbox:
        pages = json.loads(inbox.read_bytes())
        issues = [item for page in pages for item in page]
    registry=Registry(issues,json.loads(archive.read_bytes()) if archive else ())
    issues=registry.submissions
    entries, receipts = with_issues(accepted(), issues)
    repo = os.environ.get("GITHUB_REPOSITORY", "")
    if repo and not re.fullmatch(r"[a-zA-Z0-9-]+/[a-zA-Z0-9._-]+", repo):
        raise ValueError("Invalid GitHub owner/repository")
    from site_builder import build_site
    import branches
    boards = {}
    for task, reference in {**REFERENCES, PILOT: BASE}.items():
        boards[task] = dict(task=task, baseline=reference, repo=repo,
                            entries=[e for e in entries if e["task"] == task])
    region,local_receipts,_=branches.ledger(issues)
    receipts.update(local_receipts)
    import diffraction
    results,audit_receipts=diffraction.ledger(issues)
    receipts.update(audit_receipts)
    import crb, assumptions, design_loss
    designs,design_receipts=design_loss.ledger(issues)
    receipts.update(design_receipts)
    archived=json.loads(Path(__file__).with_name("array-v1-archive.json").read_bytes())
    legacy=[]
    for item in issues:
        if item["title"].startswith((crb.PREFIX,assumptions.PREFIX)):
            number=str(item["number"])
            if archived.get(number)==item["title"].split()[-1]:
                legacy.append(item)
            else:
                receipts[number]={"status":"retired"}
    reversals,crb_receipts=crb.ledger(legacy)
    receipts.update(crb_receipts)
    studies,study_receipts=assumptions.ledger(legacy)
    receipts.update(study_receipts)
    import sidelobes
    scans,scan_receipts=sidelobes.ledger(issues)
    receipts.update(scan_receipts)
    import ris
    mirrors,mirror_receipts=ris.ledger(issues)
    receipts.update(mirror_receipts)
    import airy
    shadows,shadow_receipts=airy.ledger(issues)
    receipts.update(shadow_receipts)
    import sensing
    signals,signal_receipts=sensing.ledger(issues)
    receipts.update(signal_receipts)
    import window_energy
    energies,energy_receipts=window_energy.ledger(issues)
    receipts.update(energy_receipts)
    accounts=registry.finish(receipts)
    import mw_check
    proofs,proof_receipts=mw_check.ledger(issues,enabled=lean)
    receipts.update(proof_receipts)
    import library
    transfers,transfer_receipts=library.ledger(issues,library.sources(signals,energies),enabled=lean)
    receipts.update(transfer_receipts)
    import tree_packages, tree_proofs
    archived_tree = tree_proofs.load_archived_winners() if inbox is not None else tree_packages.load_packages()
    tree_wins,tree_receipts=tree_proofs.ledger(issues,enabled=lean,archived=archived_tree)
    receipts.update(tree_receipts)
    build_site(boards, ROOT / "_site", json.loads(comments.read_bytes()) if comments else [],region,results,accounts,proofs,reversals,studies,scans,mirrors,shadows,signals,energies,receipts=receipts,designs=designs,transfers=transfers,tree_proofs=tree_wins)
    (ROOT / "_site" / "receipts.json").write_text(
        json.dumps(receipts, separators=(",", ":"))+"\n", encoding="ascii", newline="\n")
    print("Built", len(boards), "labs and", len(entries), "accepted entries.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    generate = commands.add_parser("build")
    generate.add_argument("--issues", type=Path)
    generate.add_argument("--archive", type=Path)
    generate.add_argument("--comments", type=Path)
    generate.add_argument("--lean", action="store_true", help="Recheck Lean Issues in the trusted CI sandbox")
    commands.add_parser("check").add_argument("proposed", type=Path)
    args = parser.parse_args()
    try:
        if args.command == "check":
            check_pr(args.proposed)
        else:
            build(args.issues,args.comments,args.lean,args.archive)
    except (OSError, ValueError, RecursionError, subprocess.CalledProcessError) as error:
        raise SystemExit("Check failed: " + str(error)) from None

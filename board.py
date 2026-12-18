"""Offline build and PR checks for the pilot64-v1 public benchmark."""
import argparse
from decimal import Decimal
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from score import load_submission, read_object, score

BASE = score(load_submission(ROOT / "start64.json"))
EPS = Decimal("0.000001")
NAME = re.compile(r"([a-z0-9][a-z0-9-]{0,38})_([a-z0-9-]{1,32})\.json")
DEMO = "wjc1207_example.json"


def check_entry(name, obj, author=None):
    match = NAME.fullmatch(name)
    if not match or (author is not None and author.lower() != match[1]):
        raise ValueError("Use submissions/<your-lowercase-GitHub-login>_<short-tag>.json")
    entry = score(obj)
    if entry["task"] != "pilot64-v1":
        raise ValueError("This board accepts pilot64-v1 only")
    if Decimal(str(entry["mu_worst"])) > Decimal(str(BASE["mu_worst"])) - EPS:
        raise ValueError("Try again locally. Required mu_worst <= 0.5411472162")
    entry["bonus"] = Decimal(str(entry["mu_full"])) <= Decimal(str(BASE["mu_full"])) + EPS
    entry["user"], entry["file"] = match[1], name
    entry["example"] = name == DEMO
    if entry["example"] and entry["pilots"] != [-26, -15, 1, 4, 10, 19, 23, 26]:
        raise ValueError("Reserved project example filename")
    return entry


def leaderboard(entries):
    seen = set()
    rows = []
    for item in sorted(entries, key=lambda x: (x["mu_worst"], x["mu_full"], x["file"])):
        key = tuple(item["pilots"])
        if key in seen:
            raise ValueError("This set of pilots is already on the board")
        seen.add(key)
        rows.append(item)
    return rows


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
        entries.append(check_entry(path.name, load_submission(path)))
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
    candidate = check_entry(name, json.loads(data.decode("utf-8-sig"), object_pairs_hook=read_object),
                            os.environ.get("PR_LOGIN", ""))
    leaderboard(accepted() + [candidate])
    print("Validated data:", json.dumps(candidate, ensure_ascii=True))


def build():
    entries = leaderboard(accepted())
    repo = os.environ.get("GITHUB_REPOSITORY", "")
    if repo and not re.fullmatch(r"[a-zA-Z0-9-]+/[a-zA-Z0-9._-]+", repo):
        raise ValueError("Invalid GitHub owner/repository")
    data = {"baseline": BASE, "entries": entries, "repo": repo, "task": BASE["task"]}
    encoded = json.dumps(data, ensure_ascii=True, separators=(",", ":")).replace("<", r"\u003c")
    template = (ROOT / "template.html").read_text(encoding="utf-8")
    for marker, replacement in (
        ("__BOARD_DATA__", encoded),
        ("__CSS__", (ROOT / "lab.css").read_text(encoding="utf-8")),
        ("__METRICS__", (ROOT / "metrics.js").read_text(encoding="utf-8")),
        ("__APP__", (ROOT / "lab.js").read_text(encoding="utf-8")),
    ):
        if template.count(marker) != 1:
            raise ValueError("Missing template marker " + marker)
        template = template.replace(marker, replacement)
    site = ROOT / "_site"
    site.mkdir(exist_ok=True)
    (site / "index.html").write_text(template, encoding="utf-8", newline="\n")
    (site / "board.json").write_text(encoded + "\n", encoding="utf-8", newline="\n")
    top = entries[0] if entries else BASE
    starter = {key: top[key] for key in ("task", "pilots")}
    files = {name: (ROOT / name).read_bytes() for name in
             ("score.py", "start64.json", "TASK.md", "verify.py")}
    files["best.json"] = (json.dumps(starter) + "\n").encode("ascii")
    files["board.json"] = (encoded + "\n").encode("ascii")
    with ZipFile(site / "pilot64-v1.zip", "w") as kit:
        for name, contents in files.items():
            kit.writestr(ZipInfo(name), contents, compress_type=ZIP_DEFLATED)
    print("Built _site/index.html for", len(entries), "accepted layouts.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("build")
    commands.add_parser("check").add_argument("proposed", type=Path)
    args = parser.parse_args()
    try:
        if args.command == "check":
            check_pr(args.proposed)
        else:
            build()
    except (OSError, ValueError, RecursionError, subprocess.CalledProcessError) as error:
        raise SystemExit("Check failed: " + str(error)) from None

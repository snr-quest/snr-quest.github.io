"""Keep released workshop specifications on a data-only, fast-forward Git branch."""
import json
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from identity import Registry
from workshop import fingerprint, sealed

REF = "refs/heads/workshop-archive"


def git(*args, data=None):
    return subprocess.run(["git", *args], input=data, stdout=subprocess.PIPE, check=True).stdout.strip()


def current():
    line = git("ls-remote", "origin", REF)
    if not line:
        return "", []
    sha = line.split()[0].decode("ascii")
    git("fetch", "--no-tags", "--depth=1", "origin", REF)
    return sha, json.loads(git("show", sha+":releases.json"))


def store(parent, rows):
    raw = (json.dumps(rows, indent=2, ensure_ascii=False, sort_keys=True)+"\n").encode()
    blob = git("hash-object","-w","--stdin",data=raw)
    tree = git("mktree", data=b"100644 blob "+blob+b"\treleases.json\n").decode()
    parents = ["-p",parent] if parent else []
    sha = git("-c","user.name=github-actions[bot]","-c",
              "user.email=41898282+github-actions[bot]@users.noreply.github.com",
              "commit-tree",tree,*parents,"-m","Archive independently reviewed problem specifications")
    git("push","origin",sha.decode()+":"+REF)


def main():
    parent, previous = current()
    pages = json.loads(Path(sys.argv[1]).read_bytes())
    book = Registry((r for page in pages for r in page), previous).workshop.export()
    releases = sealed(book)
    if len(sys.argv)==3:
        # The read-only build gets exactly the same starting archive as this replay.
        Path(sys.argv[2]).write_text(json.dumps(previous),encoding="utf8")
        if previous!=releases:
            with open(os.environ["GITHUB_OUTPUT"],"a",encoding="ascii") as out:
                print("seal="+fingerprint(releases),file=out)
    else:
        # A separate job rechecks live Issues before writing. Never push a stale decision.
        if fingerprint(releases)!=os.environ["EXPECTED_SEAL"]:
            raise ValueError("Workshop changed during build. Rebuild from the current Issues.")
        if releases!=previous:
            store(parent,releases)


if __name__=="__main__":
    main()

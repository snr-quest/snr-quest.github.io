"""Replay public editorial records. GitHub authenticates authors, never the JSON."""
import copy
import hashlib
import json

from research_paths import BRIEFS
import research_tree as tree
from score import read_object

PREFIX = "SNR Workshop | "
LIMITS = dict(title=140, question=1200, impact=800, assumptions=1200, verification=1200,
              sources=600, change=500)
FIELDS = {
    "suggest": {"target", "text"},
    "draft": {"target", "suggestion", "stage", *LIMITS},
    "revise": {"issue", "digest", "stage", *LIMITS},
    "review": {"issue", "digest", "decision", "reason"},
    "publish": {"issue", "digest", "approval"},
}


def fingerprint(value):
    raw = json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)
    return hashlib.sha256(raw.encode()).hexdigest()


def check_text(text, limit):
    if not isinstance(text, str) or not text.strip() or len(text)>limit or any(
            ord(c)<32 and c not in "\n\t" for c in text):
        raise ValueError("Missing, invalid or oversized text")
    text.encode("utf-8")


def parse(item):
    action = item["title"][len(PREFIX):]
    raw = item.get("body")
    if action not in FIELDS or not isinstance(raw, str) or len(raw.encode())>24000:
        raise ValueError("Unknown or oversized workshop action")
    data = json.loads(raw, object_pairs_hook=read_object)
    optional = {"draft":"plan","revise":"plan","review":"assessment"}.get(action)
    if not isinstance(data, dict) or set(data) not in (FIELDS[action], FIELDS[action] | {optional}):
        raise ValueError("Unexpected workshop fields")
    for k in ("issue","suggestion"):
        if k in data and (type(data[k]) is not int or not (int(k=="issue")<=data[k]<item["number"])):
            raise ValueError("Expected earlier Issue")
    for k in ("digest","approval"):
        if k in data and not isinstance(data[k],str):
            raise ValueError("Expected digest")
    if "target" in data and (not isinstance(data["target"],str) or
                             (data["target"]!="new" and data["target"] not in BRIEFS and
                              not tree.project(data["target"]))):
        raise ValueError("Unknown project")
    if action in ("draft","revise"):
        for key, size in LIMITS.items():
            check_text(data[key], size)
        if data["stage"] not in ("draft","review"):
            raise ValueError("Unknown stage")
    if action=="suggest":
        check_text(data["text"],1200)
    if action=="review":
        check_text(data["reason"],1000)
        if data["decision"] not in ("approve","changes"):
            raise ValueError("Unknown decision")
    return action, data


def split_plan(node, payload, threads):
    """A registered split has a fixed blueprint. New children stay editorial until code review."""
    if node["level"] >= tree.MAX_DEPTH:
        raise ValueError("Level five is terminal")
    if not isinstance(payload, dict) or set(payload) != {"basis","children"} or payload["basis"] != node["basis"]:
        raise ValueError("Expected current tree basis")
    children = payload["children"]
    if not isinstance(children, list):
        raise ValueError("Expected a child list")
    if node["children"]:
        if children:
            raise ValueError("Cannot split an existing plan again")
        children = [{k:tree.registry()[c][k][1] for k in ("claim","reduction")} for c in node["children"]]
    else:
        if not 2 <= len(children) <= 4:
            raise ValueError("Expected two to four children")
        seen = {tree.canonical(s) for r in tree.registry().values() for s in r["claim"]}
        for r in threads:
            if r["target"] != tree.PREFIX + node["id"]:
                for c in r["versions"][-1].get("plan",{}).get("children",[]):
                    seen.add(tree.canonical(c["claim"]))
        for c in children:
            if not isinstance(c,dict) or set(c)!={"claim","reduction"}:
                raise ValueError("Expected claim and difficulty reduction")
            check_text(c["claim"], 800)
            check_text(c["reduction"], 500)
            token = tree.canonical(c["claim"])
            if not token or token in seen:
                raise ValueError("Repeated child or existing obligation")
            seen.add(token)
    return dict(basis=node["basis"], level=node["level"], votes=node["votes"],
                children=children, registered=bool(node["split"]))


def assess(plan, value):
    """Approvers must explain coverage and the reduction for every sibling, including the hardest."""
    if not isinstance(value,dict) or set(value)!={"coverage","hardest","children"}:
        raise ValueError("Missing independent assessment")
    check_text(value["coverage"],600)
    check_text(value["hardest"],600)
    answers = value["children"]
    if not isinstance(answers,list) or len(answers)!=len(plan["children"]):
        raise ValueError("Assess every child")
    for answer in answers:
        check_text(answer,400)
    if len({tree.canonical(s) for s in answers})!=len(answers):
        raise ValueError("Each child needs its own assessment")
    return value


def credits(thread):
    return {v["owner_id"] for v in thread["versions"]} | (
        {thread["suggestion"]["owner_id"]} if thread["suggestion"] else set())


class Workshop:
    def __init__(self, archive=()):
        self.suggestions = {}
        self.threads = {}
        self.locked = {}
        for record in copy.deepcopy(archive):
            if record["target"].startswith(tree.PREFIX) and any(
                    r["target"]==record["target"] for r in self.threads.values()):
                raise ValueError("Duplicate archived decomposition")
            self.threads[record["issue"]] = record
            self.freeze(record)

    def freeze(self, thread):
        # Sealed data on the trusted archive branch takes precedence over mutable Issues.
        for version in thread["versions"]:
            self.locked[version["issue"]] = "archived"
            for review in version["reviews"]:
                self.locked[review["issue"]] = "reviewed"
        self.locked[thread["publication"]["issue"]] = "published"

    def apply(self, n, uid, login, item, can):
        if n in self.locked:
            return self.locked[n]
        action, data = parse(item)
        permission = dict(suggest="suggest", draft="propose", revise="propose",
                          review="review", publish="publish")[action]
        if not can(uid, permission):
            return "forbidden"
        author = dict(issue=n, owner_id=uid, user=login)
        if action=="suggest":
            self.suggestions[n] = dict(author, **data)
            return "suggested"
        if action=="draft":
            source = self.suggestions.get(data["suggestion"])
            if data["suggestion"] and (not source or source["target"]!=data["target"]):
                return "stale"
            thread = dict(issue=n, target=data["target"], suggestion=source, versions=[])
        else:
            thread = self.threads.get(data["issue"])
            if not thread:
                return "stale"
            head = thread["versions"][-1]
            if n<=thread.get("publication",head)["issue"] or data["digest"]!=head["digest"]:
                return "stale"
            if action!="revise" and "publication" in thread:
                return "sealed"
        if action in ("draft","revise"):
            node = tree.project(thread["target"])
            extra = {}
            if node:
                if not can(uid,"publish"):
                    return "forbidden"
                if action=="draft" and any(r["target"]==thread["target"] for r in self.threads.values()):
                    return "duplicate"
                extra["plan"] = split_plan(node,data.get("plan"),self.threads.values())
            elif "plan" in data:
                raise ValueError("Split plans require a Research Tree parent")
            if action=="revise":
                if all(data[k]==head[k] for k in (*LIMITS,"stage")) and extra.get("plan")==head.get("plan"):
                    return "duplicate"
                # Keep previous releases and all their signed decisions accessible.
                thread.pop("publication",None)
            fields = {k:data[k] for k in LIMITS} | extra
            # Bind provenance, parent version and version author, independent of login renames.
            parent = data.get("digest") or (thread["suggestion"] and
                {k:v for k,v in thread["suggestion"].items() if k!="user"})
            digest = fingerprint([n,uid,thread["target"],parent,data["stage"],fields])
            version = dict(author, **fields, stage=data["stage"], digest=digest, reviews=[])
            thread["versions"].append(version)
            self.threads[thread["issue"]] = thread
            return "drafted" if version["stage"]=="draft" else "awaiting_review"
        if uid in credits(thread):
            return "conflict"
        if head["stage"]!="review":
            return "not_ready"
        reviews = head["reviews"]
        plan = head.get("plan")
        if plan and plan["basis"] != tree.project(thread["target"])["basis"]:
            return "stale"
        if any(r["owner_id"]==uid for r in reviews):
            return "conflict"
        if action=="review":
            if plan and data["decision"]=="approve":
                author["assessment"] = assess(plan,data.get("assessment"))
            elif "assessment" in data:
                raise ValueError("Unexpected assessment")
            reviews.append(dict(author, decision=data["decision"], reason=data["reason"]))
            return "reviewed"
        if len(reviews) < (plan["votes"] if plan else 1) or any(r["decision"]!="approve" for r in reviews):
            return "not_ready"
        if data["approval"]!=fingerprint(reviews):
            return "stale"
        publication = dict(author, approval=data["approval"])
        thread["publication"] = head["publication"] = publication
        self.freeze(thread)
        return "published"

    def export(self):
        for thread in self.threads.values():
            head = thread["versions"][-1]
            votes = head["reviews"]
            if "publication" in thread:
                status = "published"
            elif head["stage"]=="draft":
                status = "draft"
            elif any(r["decision"]=="changes" for r in votes):
                status = "changes"
            else:
                status = "ready" if len(votes)>=head.get("plan",{}).get("votes",1) else "review"
            thread.update(status=status, approval=fingerprint(votes))
        return dict(threads=list(self.threads.values()),suggestions=list(self.suggestions.values()))


def sealed(book):
    """Archive only the prefix ending at the most recent release of each problem."""
    rows = []
    for thread in sorted(book["threads"],key=lambda r:r["issue"]):
        versions = thread["versions"]
        for i in reversed(range(len(versions))):
            if "publication" in versions[i]:
                rows.append(dict(issue=thread["issue"],target=thread["target"],
                                 suggestion=thread["suggestion"],versions=versions[:i+1],
                                 publication=versions[i]["publication"]))
                break
    return rows

"""Rebuild public identities and permissions from GitHub-authenticated Issue authors."""
from datetime import datetime
import json
import re
import workshop

from score import read_object

# Founding Maintainers start with the Maintainer role on the site.
# Other accounts still require independent approval, and no account may self-approve, self-review or self-publish.
FOUNDING_MAINTAINERS = {85719815: "wjc1207"}
ROLE_ADMINS = tuple(FOUNDING_MAINTAINERS)
PREFIX = "SNR Account | "
AGENT_PREFIX = re.compile(r"^SNR Agent #([1-9][0-9]{0,14}) \| (SNR (?:Quest|Branch|Diffraction|Lean|Library|Tree|Design|CRB|Assumption|SENF|RIS|Airy|Sensing|Window) \| .+)$")
# At migration there were two pending invitations, no accepted editorial roles.
# Only a matching pair from the old protocol can offer the combined permission.
LAST_LEGACY_INVITE = 38
USER_SUBMIT_COOLDOWN = 60
RATE_LIMIT_SINCE_ISSUE = 117
BASE = ("register_agent","submit","verify","request_role","suggest")
PERMISSIONS = {"visitor":(), "researcher":BASE,
               "planner":BASE+("propose","review"),
               "maintainer":BASE+("review","propose","decide_role","publish")}
ACTIONS = {
    "device":{"key"},
    "agent":{"name","model"},
    "invite":{"subject","role"},
    "accept":{"invitation","role"},
    "request":{"role"},
    "approve":{"request","subject","role"},
    "decline":{"request","subject","role"},
    "verify":{"issue","digest","value"},
    "review":{"issue","digest","decision"},
}


def valid_id(value):
    return type(value) is int and 0<value<2**53


def _iso_timestamp(value):
    if type(value) is not str or not value:
        return None
    try:
        dt = datetime.fromisoformat(value.replace("Z", "+00:00"))
        if dt.tzinfo is None:
            return None
        return dt.timestamp()
    except ValueError:
        return None


def actor(user):
    """Never read identity, privileges or ownership from the submitted data."""
    if (type(user) is dict and valid_id(user.get("id")) and user.get("type")=="User"
            and type(user.get("login")) is str
            and re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9-]{0,38}",user["login"])):
        return user["id"],user["login"].lower()
    raise ValueError("A signed-in GitHub user is required")


def payload(action,data):
    if action not in ACTIONS or type(data) is not dict or set(data)!=ACTIONS[action]:
        raise ValueError("Invalid account action or fields")
    return dict(title=PREFIX+action,body=json.dumps(data,sort_keys=True,separators=(",",":")))


def parse(item,action):
    raw=item.get("body")
    if type(raw) is not str or len(raw.encode("utf-8"))>1024:
        raise ValueError("Invalid account record")
    body=json.loads(raw,object_pairs_hook=read_object)
    payload(action,body)
    return body


def with_agent(data,agent,uid,registry):
    if agent is None:
        return data
    if not valid_id(agent) or registry.agents.get(agent,{}).get("owner_id")!=uid:
        raise ValueError("Agent must be registered by the signed-in GitHub user")
    return dict(data,title=f"SNR Agent #{agent} | "+data["title"])


class Registry:
    def __init__(self,issues,archive=()):
        self.workshop=workshop.Workshop(archive)
        self.invites={}
        self.legacy_pairs={}
        self.invite_aliases={}
        self.users={uid:dict(id=uid,user=login,role="maintainer")
                    for uid,login in FOUNDING_MAINTAINERS.items()}
        self.devices=[]
        self.agents={}
        self.requests={}
        self.receipts={}
        self.submissions=[]
        self.pending=[]
        self.by_number={}
        self.agent_names=set()
        last_submit_ts={}
        rows=[item for item in issues if type(item) is dict and valid_id(item.get("number"))
              and "pull_request" not in item and item.get("state")=="open"
              and type(item.get("title")) is str]
        for item in sorted(rows,key=lambda r:r["number"]):
            n=item["number"]
            title=item["title"]
            if not title.startswith(("SNR Quest | ","SNR Branch | ","SNR Diffraction | ",
                                     "SNR Lean | ", "SNR Library | ", "SNR Tree | ", "SNR Design | ", "SNR CRB | ", "SNR Assumption | ", "SNR SENF | ", "SNR RIS | ", "SNR Airy | ", "SNR Sensing | ", "SNR Window | ", "SNR Agent #", PREFIX, workshop.PREFIX)):
                continue
            if n in self.workshop.locked:
                self.receipts[str(n)]=dict(action="workshop",status=self.workshop.locked[n])
                continue
            if n in self.by_number:
                continue
            try:
                uid,user=actor(item.get("user"))
                self.by_number[n]=item
                self.users.setdefault(uid,dict(id=uid,role="researcher"))["user"]=user
                if title.startswith(workshop.PREFIX):
                    status=self.workshop.apply(n,uid,user,item,self.can)
                    self.receipts[str(n)]=dict(action="workshop",status=status,owner_id=uid)
                elif title.startswith(PREFIX):
                    action=title[len(PREFIX):]
                    body=parse(item,action)
                    status=self.apply(n,uid,action,body)
                    self.receipts[str(n)]=dict(action=action,status=status,owner_id=uid)
                else:
                    agent=None
                    if title.startswith("SNR Agent #"):
                        match=AGENT_PREFIX.fullmatch(title)
                        if not match:
                            raise ValueError("Malformed agent attribution")
                        agent=int(match[1])
                        if self.agents.get(agent,{}).get("owner_id")!=uid:
                            raise ValueError("Unowned or inactive agent")
                        title=match[2]
                    ts=_iso_timestamp(item.get("created_at"))
                    if n>RATE_LIMIT_SINCE_ISSUE and ts is not None:
                        prev=last_submit_ts.get(uid)
                        if prev is not None and ts-prev<USER_SUBMIT_COOLDOWN:
                            tail=title.split()[-1]
                            rec=dict(status="rate_limited",owner_id=uid,retry_after=USER_SUBMIT_COOLDOWN)
                            if re.fullmatch(r"[0-9a-f]{20}",tail):
                                rec["digest"]=tail
                            self.receipts[str(n)]=rec
                            continue
                        last_submit_ts[uid]=ts
                    elif ts is not None:
                        last_submit_ts[uid]=ts
                    self.submissions.append(dict(item,title=title,agent=agent))
            except (RecursionError,ValueError,OverflowError):
                self.receipts[str(n)]={"status":"invalid"}

    def can(self,uid,permission):
        role=self.users.get(uid,{}).get("role","visitor")
        return permission in PERMISSIONS[role] or (permission=="decide_role" and uid in ROLE_ADMINS)

    def apply(self,n,uid,action,data):
        if action=="device":
            if type(data["key"]) is not str or not re.fullmatch("[a-f0-9]{64}",data["key"]):
                raise ValueError("Invalid browser binding")
            self.devices.append(dict(issue=n,owner_id=uid,key=data["key"]))
            return "bound"
        if action=="agent":
            name,model=data["name"],data["model"]
            if (type(name) is not str or not re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9._-]{0,31}",name)
                    or type(model) is not str or not re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9 ._+/-]{0,47}",model)):
                raise ValueError("Invalid agent name or model")
            key=uid,name.lower()
            if key in self.agent_names:
                return "duplicate"
            self.agent_names.add(key)
            self.agents[n]=dict(issue=n,owner_id=uid,name=name,model=model)
            return "registered"
        if action=="invite":
            if not self.can(uid,"decide_role"):
                return "forbidden"
            role,subject=data["role"],data["subject"]
            legacy=n<=LAST_LEGACY_INVITE and role in ("curator","reviewer")
            if (role!="planner" and not legacy) or not valid_id(subject):
                raise ValueError("Expected Planner and a GitHub ID")
            if subject==uid:
                return "self_review"
            if self.can(subject,"propose"):
                return "already_granted"
            if any(x["subject"]==subject for x in self.invites.values()):
                return "duplicate"
            invitation=dict(issue=n,issuer=uid,subject=subject,role="planner",status="invited")
            if legacy:
                pair=self.legacy_pairs.setdefault((uid,subject),{})
                if role in pair:
                    return "duplicate"
                pair[role]=n
                if len(pair)<2:
                    return "incomplete_legacy"
                first=min(pair.values())
                invitation.update(issue=first,linked_issue=n)
                self.invite_aliases[n]=first
                self.receipts[str(first)]["status"]="invited"
            self.invites[invitation["issue"]]=invitation
            return "invited"
        if action=="accept":
            if not valid_id(data["invitation"]):
                raise ValueError("Invalid invitation number")
            ref=data["invitation"]
            invitation=self.invites.get(self.invite_aliases.get(ref,ref))
            if not invitation or invitation["role"]!=data["role"]:
                return "stale"
            if uid!=invitation["subject"]:
                return "forbidden"
            if invitation["status"]!="invited":
                return "duplicate"
            if self.users[uid]["role"]!="maintainer":
                self.users[uid]["role"]="planner"
            invitation.update(status="accepted",acceptance=n)
            self.receipts[str(invitation["issue"])]["status"]="accepted"
            if "linked_issue" in invitation:
                self.receipts[str(invitation["linked_issue"])]["status"]="accepted"
            return "accepted"
        if action=="request":
            role=data["role"]
            if role!="maintainer":
                raise ValueError("Unknown role")
            if self.users[uid]["role"]=="maintainer":
                return "already_granted"
            if any(r["owner_id"]==uid and r["role"]==role and r["status"]=="pending"
                   for r in self.requests.values()):
                return "duplicate"
            self.requests[n]=dict(issue=n,owner_id=uid,role=role,status="pending")
            return "pending"
        if action in ("approve","decline"):
            if not self.can(uid,"decide_role"):
                return "forbidden"
            if not valid_id(data["request"]) or not valid_id(data["subject"]):
                raise ValueError("Expected request number and user ID")
            req=self.requests.get(data["request"])
            if (not req or req["role"]!=data["role"] or req["owner_id"]!=data["subject"]
                    or req["status"]!="pending"):
                return "stale"
            if uid==req["owner_id"]:
                return "self_review"
            status="approved" if action=="approve" else "declined"
            req.update(status=status,decision=n,decided_by=uid)
            self.receipts[str(req["issue"])]["status"]=status
            if status=="approved":
                person=self.users[req["owner_id"]]
                person["role"]="maintainer"
            return status
        if action in ("verify","review"):
            if not self.can(uid,action):
                return "forbidden"
            if (not valid_id(data["issue"]) or data["issue"]>=n or type(data["digest"]) is not str
                    or not re.fullmatch("[a-f0-9]{20}",data["digest"])):
                raise ValueError("Invalid result reference")
            if action=="verify" and type(data["value"]) is not int:
                raise ValueError("Expected the recomputed integer metric")
            if action=="review" and data["decision"] not in ("confirm","dispute"):
                raise ValueError("Invalid decision")
            self.pending.append((n,uid,action,data))
            return "pending"
        raise ValueError("Not an account action")

    def finish(self,receipts):
        """Only independently scored public results may receive signed-in checks."""
        results={}
        for item in self.submissions:
            n=item["number"]
            rec=receipts.get(str(n),{})
            if rec.get("status")!="verified":
                continue
            uid,_=actor(item["user"])
            rec.update(owner_id=uid,agent=item["agent"])
            results[n]=dict(issue=n,owner_id=uid,task=rec["task"],agent=item["agent"],
                            digest=rec["digest"],value=rec["value"],
                            candidate=json.loads(item["body"],object_pairs_hook=read_object),
                            verifications=[],reviews=[])
        seen=set()
        for n,uid,action,data in self.pending:
            result=results.get(data["issue"])
            key=(uid,action,data["issue"])
            if not result or result["digest"]!=data["digest"]:
                status="stale"
            elif result["owner_id"]==uid:
                status="self_review"
            elif key in seen:
                status="duplicate"
            elif action=="verify" and result["value"]!=data["value"]:
                status="mismatch"
            else:
                seen.add(key)
                record=dict(issue=n,owner_id=uid)
                if action=="review":
                    result["reviews"].append(dict(record,decision=data["decision"]))
                    status="reviewed"
                else:
                    result["verifications"].append(record)
                    status="reproduced"
            self.receipts[str(n)]["status"]=status
        receipts.update(self.receipts)
        return dict(users=list(self.users.values()),agents=list(self.agents.values()),devices=self.devices,
                    invites=list(self.invites.values()),workshop=self.workshop.export(),
                    requests=list(self.requests.values()),results=list(results.values()),
                    permissions=PERMISSIONS,role_admins=ROLE_ADMINS)

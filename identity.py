"""Rebuild public identities and permissions from GitHub-authenticated Issue authors."""
import json
import re
import workshop

from score import read_object

# The bootstrap account may invite others and decide maintainer requests.
# This does not grant a site role, repository permissions or an exception to self-review.
ROLE_ADMINS = (85719815,)
PREFIX = "SNR Account | "
AGENT_PREFIX = re.compile(r"^SNR Agent #([1-9][0-9]{0,14}) \| (SNR (?:Quest|Branch|Diffraction|Lean|Design|CRB|Assumption|SENF|RIS|Airy|Sensing|Window) \| .+)$")
INVITED = ("curator", "reviewer")
BASE = ("register_agent","submit","verify","request_role","suggest")
PERMISSIONS = {"visitor":(), "researcher":BASE,
               "curator":BASE+("propose",),
               "reviewer":BASE+("review",),
               "curator_reviewer":BASE+("propose","review"),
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
        self.users={}
        self.devices=[]
        self.agents={}
        self.requests={}
        self.receipts={}
        self.submissions=[]
        self.pending=[]
        self.by_number={}
        self.agent_names=set()
        rows=[item for item in issues if type(item) is dict and valid_id(item.get("number"))
              and "pull_request" not in item and item.get("state")=="open"
              and type(item.get("title")) is str]
        for item in sorted(rows,key=lambda r:r["number"]):
            n=item["number"]
            title=item["title"]
            if not title.startswith(("SNR Quest | ","SNR Branch | ","SNR Diffraction | ",
                                     "SNR Lean | ", "SNR Design | ", "SNR CRB | ", "SNR Assumption | ", "SNR SENF | ", "SNR RIS | ", "SNR Airy | ", "SNR Sensing | ", "SNR Window | ", "SNR Agent #", PREFIX, workshop.PREFIX)):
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
            if role not in INVITED or not valid_id(subject):
                raise ValueError("Expected Curator or Reviewer and a GitHub ID")
            if subject==uid:
                return "self_review"
            if self.can(subject,"review" if role=="reviewer" else "propose"):
                return "already_granted"
            if any(x["subject"]==subject and x["role"]==role for x in self.invites.values()):
                return "duplicate"
            self.invites[n]=dict(issue=n,issuer=uid,subject=subject,role=role,status="invited")
            return "invited"
        if action=="accept":
            if not valid_id(data["invitation"]):
                raise ValueError("Invalid invitation number")
            invitation=self.invites.get(data["invitation"])
            if not invitation or invitation["role"]!=data["role"]:
                return "stale"
            if uid!=invitation["subject"]:
                return "forbidden"
            if invitation["status"]!="invited":
                return "duplicate"
            role=self.users[uid]["role"]
            if role!="maintainer":
                self.users[uid]["role"]=invitation["role"] if role=="researcher" else "curator_reviewer"
            invitation.update(status="accepted",acceptance=n)
            self.receipts[str(invitation["issue"])]["status"]="accepted"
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

"""Public search reservations. One GitHub comment per run, never an answer or a score."""
from datetime import datetime, timezone, timedelta
import json
import re
import sys
import time

REPO = "snr-quest/snr-quest.github.io"
SITE = "https://snr-quest.github.io/"
HUB = 3
ISSUES = f"repos/{REPO}/issues"
THREAD = f"{ISSUES}/{HUB}"
TTL = 300
INTERVAL = 60
PROTOCOL = re.compile(
    r"SNRQ1 \| (array27-v1|labs451-v1|del16-v1|pilot64-v1|sim-rs-v1|mw-v1|crb-v1|es-v1|cd-v1|crb-array-v1|nf-assumptions-v1|crb-design-v2|nf-design-v2|senf-lobes-v1|ris-300-v1|airy-128-v1|error-sensing-v2|window-energy-v1) \| (seed|case|audit|lemma|study|design|focus|mirror|shadow|residual|energy) ([0-9]{1,10})"
    r" \| ([0-9]{1,6})/([0-9]{1,6}) \| (running|checking|finished|released)"
)


def decode(item):
    """Only GitHub supplies the username, comment ID and timestamps."""
    if not isinstance(item,dict) or item.get("issue_url")!="https://api.github.com/"+THREAD:
        return None
    raw = item.get("body")
    match = PROTOCOL.fullmatch(raw) if type(raw) is str and len(raw)<=120 else None
    if not match:
        return None
    task, scope, seed, done, total, state = match.groups()
    seed, done, total = int(seed), int(done), int(total)
    if not (0<=seed<2**32 and 0<=done<=total<=500000 and total>0):
        return None
    if state in ("checking","finished") and done!=total:
        return None
    limits={"mw-v1":("MW",18),"crb-v1":("CR",12),"es-v1":("ES",28),"cd-v1":("ED",16)}
    if scope=="design" or task in ("crb-design-v2","nf-design-v2"):
        from design_loss import TASKS,cases
        if task not in TASKS or scope!="design" or not 1<=seed<=len(cases(task)) or total>2000:
            return None
        seed=cases(task)[seed-1]
    elif scope=="energy" or task=="window-energy-v1":
        if task!="window-energy-v1" or scope!="energy" or not 1<=seed<=6 or total>2000:
            return None
        seed="C"+("90","95","99")[(seed-1)%3]+("Q" if (seed-1)%6<3 else "R")
    elif scope=="residual" or task=="error-sensing-v2":
        if task!="error-sensing-v2" or scope!="residual" or not 1<=seed<=4 or total>5000:
            return None
        seed=("C04","C06","C08","C09")[seed-1]
    elif scope=="shadow" or task=="airy-128-v1":
        if task!="airy-128-v1" or scope!="shadow" or not 1<=seed<=8 or total>5000:
            return None
        seed=("C70","C75","C80","C83","R70","R75","R80","R83")[seed-1]
    elif scope=="mirror" or task=="ris-300-v1":
        if task!="ris-300-v1" or scope!="mirror" or not 1<=seed<=4 or total>961:
            return None
        seed=("C08","C10","C12","C15")[seed-1]
    elif scope=="focus" or task=="senf-lobes-v1":
        if task!="senf-lobes-v1" or scope!="focus" or not 1<=seed<=4 or total>20000:
            return None
        seed=("F00","F15","F30","F45")[seed-1]
    elif scope=="study" or task=="nf-assumptions-v1":
        if task!="nf-assumptions-v1" or scope!="study" or not 1<=seed<=16 or not 2<=total<=100000:
            return None
        seed="GPAW"[(seed-1)//4]+("32","64","128","ALL")[(seed-1)%4]
    elif scope=="lemma" or task in limits:
        if scope!="lemma" or task not in limits or not 1<=seed<=limits[task][1] or total!=1:
            return None
        seed=f"{limits[task][0]}{seed:02d}"
    elif scope=="audit" or task=="sim-rs-v1":
        if scope!="audit" or task!="sim-rs-v1" or not 2<=seed<=10:
            return None
        seed=audit_id(seed)
    elif scope=="case":
        if task!="del16-v1" or not 1<=seed<=1140:
            return None
        seed=f"B{seed:04d}"
    try:
        login = item["user"]["login"]
        ident = item["id"]
        stamp = int(datetime.strptime(item["updated_at"],"%Y-%m-%dT%H:%M:%SZ")
                    .replace(tzinfo=timezone.utc).timestamp())
        if not re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9-]{0,38}",login):
            return None
        if type(ident) is not int or not 0<ident<2**53:
            return None
    except (ValueError, KeyError, TypeError, OverflowError):
        return None
    return dict(id=ident,task=task,user=login.lower(),seed=seed,done=done,total=total,
                state=state,updated=stamp)


def active(api, now=None):
    now = int(time.time()) if now is None else now
    since = datetime.fromtimestamp(now,timezone.utc)-timedelta(seconds=TTL+30)
    path = THREAD+"/comments?per_page=100&since="+since.strftime("%Y-%m-%dT%H:%M:%SZ")
    claims = {}
    for page in api(path,paginate=True):
        for raw in page:
            r = decode(raw)
            if (not r or r["state"] not in ("running","checking")
                    or not -30<=now-r["updated"]<TTL):
                continue
            key = r["task"],r["seed"]
            if key not in claims or claims[key]["id"]>r["id"]:
                claims[key]=r
    return claims


class Reservation:
    def __init__(self, api, task, seed, total):
        self.api, self.task, self.seed, self.total = api, task, seed, total
        self.done, self.ident = 0, None
        self.tick = 0
        self.user = ""
        self.warning = None

    def payload(self, state):
        return {"body":f"SNRQ1 | {self.task} | seed {self.seed} | {self.done}/{self.total} | {state}"}

    def key(self):
        return self.task,self.seed

    def acquire(self):
        if not 0<=self.seed<2**32 or not 1<=self.total<=500000:
            raise ValueError("Tracked seeds use 0..4294967295 and a budget of 1..500000")
        key = self.key()
        if key in active(self.api):
            raise ValueError("Already reserved. Choose another seed or branch.")
        response = self.api(THREAD+"/comments",data=self.payload("running"))
        r = decode(response)
        if not r or (r["task"],r["seed"])!=key or response["body"]!=self.payload("running")["body"]:
            raise ValueError("Unexpected claim receipt. Inspect the activity thread before retrying.")
        self.ident,self.user = r["id"],r["user"]
        self.tick = time.monotonic()
        # The lowest GitHub ID wins a simultaneous claim. An API read may lag a write.
        holder = active(self.api).get(key)
        if holder and holder["id"]<self.ident:
            raise ValueError("Earlier reservation won. Choose another seed or branch.")
        field = "case" if self.task in ("crb-design-v2","nf-design-v2","nf-assumptions-v1","senf-lobes-v1","ris-300-v1","airy-128-v1","error-sensing-v2","window-energy-v1") else "lemma" if self.task in ("mw-v1","crb-v1","es-v1","cd-v1") else "audit" if self.task=="sim-rs-v1" else "branch" if isinstance(key[1],str) else "seed"
        print(json.dumps({"status":"claimed","task":self.task,field:key[1],
                          "activity":self.link,"comment_id":self.ident,"expires_after_seconds":TTL}),flush=True)

    @property
    def link(self):
        return f"https://github.com/{REPO}/issues/{HUB}#issuecomment-{self.ident}"

    def update(self,state):
        # The ID comes exclusively from the POST response for this run.
        if self.ident is None:
            return
        endpoint = f"{ISSUES}/comments/{self.ident}"
        payload = self.payload(state)
        try:
            # A replay replaces the same body on the same comment. Never replay a POST.
            for delay in (0, 2, 5):
                if delay:
                    time.sleep(delay)
                try:
                    item = self.api(endpoint, data=payload, method="PATCH")
                    break
                except (ValueError,OSError):
                    if delay==5:
                        raise
            r = decode(item)
            if not r or r["user"]!=self.user or r["id"]!=self.ident or item["body"]!=payload["body"]:
                raise ValueError("Unexpected activity response")
            self.warning = None
        except (ValueError,OSError):
            self.warning = "Activity sync failed. Check the thread. Stale reservations expire automatically."
            print(self.warning,file=sys.stderr)
        self.tick = time.monotonic()

    def heartbeat(self, state):
        if time.monotonic()-self.tick>=INTERVAL:
            self.update(state)

    def progress(self, done):
        self.done = done
        self.heartbeat("running")

    def close(self, completed):
        if self.ident is not None:
            self.update("finished" if completed and self.done==self.total else "released")


class BranchReservation(Reservation):
    def key(self):
        return self.task,f"B{self.seed:04d}"

    def payload(self,state):
        return {"body":f"SNRQ1 | {self.task} | case {self.seed} | {self.done}/{self.total} | {state}"}


def audit_id(n):
    return f"L{n}"


class AuditReservation(Reservation):
    def key(self):
        return self.task,audit_id(self.seed)

    def payload(self,state):
        return {"body":f"SNRQ1 | {self.task} | audit {self.seed} | {self.done}/{self.total} | {state}"}

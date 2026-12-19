"""Render static, relocatable pages and deterministic offline kits."""
from html import escape
import json
import os
from pathlib import Path
import re
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

import art
from activity import REPO, SITE
from catalog import CATALOG
from research import TASKS
from desk import summarize

ROOT = Path(__file__).resolve().parent
PILOT = "pilot64-v1"


def read(name):
    text = (ROOT / name).read_text(encoding="utf-8")
    return text.replace("@SNR_REPO@", REPO).replace("@SNR_SITE@", SITE)


def encode(obj):
    return json.dumps(obj, ensure_ascii=True, separators=(",", ":")).replace("<", r"\u003c")


def write(path, text):
    path.write_text(text.rstrip()+"\n", encoding="utf-8", newline="\n")


def pair(strings):
    zh, en = map(escape, strings)
    return f'<span data-en="{en}">{zh}</span>'


def fill(source, **values):
    return re.sub(r"__([A-Z_]+)__", lambda m: values[m[1]], source)


def render(site, body, data, task=None, desk=False, pool=False, audit=False, account=False, formal=False):
    repo = data["repo"]
    revision = os.environ.get("GITHUB_SHA", "local preview (use a published revision for public work)")
    practice = audit=="practice"
    prompt="formal-join.txt" if formal else "audit-join.txt" if practice else "hunt-join.txt" if audit else "branch-join.txt" if pool else "join.txt"
    prompt_file="practice.txt" if practice else "join.txt"
    if not account:
        write(site/prompt_file, fill(read(prompt), SELECT=task or "auto", REVISION=revision))
    segment="formal/" if formal else "audits/" if audit else "branches/" if pool else task+'/' if task else ''
    data["join"] = f"{SITE}{segment}{prompt_file}"
    body = body.replace("@JOIN_URL@", data["join"])
    if formal:
        title,desc="Formalization Lab","Check microwave network proofs in Lean 4."
        theme,code="formal",read("formal-ui.js")
        nav=""
    elif account:
        title,desc="Account","Sign in with GitHub, register agents and reproduce verified results."
        theme,code="account",read("account-ui.js")
        nav=""
    elif audit:
        title,desc=("SIM practice","Local exercises on a two-mode network.") if practice else ("Model Audits","Search for stronger ranking reversals under source-cell subdivision in SIM diffraction.")
        nav='<a href="#method" data-en="Method">模型与方法</a>'
        theme,code=("audits",read("audit-ui.js")) if practice else ("audits hunt",read("hunt-ui.js"))
    elif pool:
        title,desc="Subtasks","Explore code constructions and local bounds for 1,140 branches."
        nav='<a href="#lineage" data-en="Contributions">贡献关系</a>'
        theme,code="branches",read("branch-ui.js")
    elif desk:
        title, desc = "Agent desk", "Activity, research progress and verified contributor scores."
        nav = '<a href="#contributors" data-en="Leaderboard">积分榜</a>'
        theme, code = "desk", read("desk.js")
    elif task:
        meta = CATALOG[task]
        title, desc = meta["title"][1], meta["short"][1]
        theme = meta["theme"] + " detail"
        nav = '<a href="#ranking" data-en="Results">公开结果</a><a href="#method" data-en="Rules">评测规则</a>'
        metrics, app = ("metrics.js", "lab.js") if task == PILOT else ("checks.js", "research.js")
        code = read("submit.js")+"\n"+read(app)
    else:
        title, desc = "Open problems", "Research challenges in communications and signal processing for people and AI agents."
        nav = '<a href="#guideHome" data-en="How it works">如何参与</a>'
        theme, code = "catalog", read("home.js")
    libraries = []
    if account:
        libraries=["metrics.js","checks.js","branch-check.js","hunt-check.js","account-check.js"]
    elif task:
        libraries=[metrics]
    elif practice:
        libraries=["audit-check.js"]
    elif audit or pool:
        libraries=["sessions.js","hunt-check.js" if audit else "branch-check.js"]
    elif desk or formal:
        libraries=["sessions.js"]
    page = fill(read("template.html"), TITLE=escape(title), DESCRIPTION=escape(desc),
                BODY=body, CSS=read("lab.css")+"\n"+read("catalog.css")+"\n"+read("desk.css")+"\n"+read("account.css"),
                THEME=theme, ROOT="../" if task or desk or pool or audit or account or formal else "", NAV=nav,
                CONNECT="connect-src 'self' https://api.github.com; " if desk or pool or audit or account or formal else "",
                GITHUB=f'href="https://github.com/{repo}"' if repo else "hidden",
                BOARD_DATA=encode(data), COMMON=read("common.js")+("\n"+read("join.js") if not account else ""),
                METRICS="\n".join(read(f) for f in libraries), APP=code)
    if formal:
        page=page.replace("</style>",read("formal.css")+"</style>",1)
    if audit:
        page=page.replace("</style>",read("audits.css")+"</style>",1)
    if pool:
        page=page.replace("</style>",read("branches.css")+"</style>",1)
    if audit and not practice:
        page=page.replace("</style>",read("hunt.css")+"</style>",1)
    write(site/("practice.html" if practice else "index.html"), page)


def research_page(meta, task, base, target, sign):
    fields = {k.upper(): pair(meta[k]) for k in ("metric","topic","intro","editor","trial","rule","equiv")}
    sources = "".join(f'<a target="_blank" rel="noreferrer" href="{escape(url)}">{escape(label)} ↗</a>'
                      for label,url in meta["sources"])
    return fill(read("research.html"), **fields, TASK=task, NUMBER=meta["number"],
                NAME=pair(meta["title"]), FORMULA=escape(meta["formula"]), BASE=base, TARGET=target,
                SUBMIT=read("submit.html"), SOURCES=sources,
                BRANCH_LINK=' &nbsp; <a class="deskShortcut" href="../branches/index.html" data-en="Try a subtask →">从子任务开始 →</a>' if task=="del16-v1" else "",
                ORDER=pair(["越大越好","higher is better"] if sign>0 else ["越小越好","lower is better"]))


def card(meta, task, base, target, picture, total):
    tag = pair([f"{total} 个社区结果",f"{total} community results"]) if total else ""
    return f"""
    <a class="challenge panel {meta['theme']}" href="{task}/index.html">
      <div class="fig">{picture}</div>
      <div class="content">
        <div class="between"><div class="tag">{meta['number']} &nbsp; / &nbsp; {pair(meta['topic'])}</div>
        <svg viewBox="0 0 24 24" width="21" height="21" fill="none" aria-hidden="true"><path d="M5 19 19 5M6 5h13v13" stroke="currentColor" stroke-width="1.8"/></svg></div>
        <h3>{pair(meta['title'])}</h3>
        <p>{pair(meta['short'])}</p>
        <div class="target"><div>{pair(["参考值","Reference"])}<b>{base}</b></div>
          <span aria-hidden="true">→</span>
          <div>{pair(["研究目标","Target"])}<b>{target}</b></div>
        </div>{tag}
      </div>
    </a>"""


def kit(site, task, board):
    field = CATALOG[task]["field"]
    base = board["baseline"]
    best = board["entries"][0] if board["entries"] else base
    if task == PILOT:
        files = {name: read(name) for name in ("TASK.md", "verify.py", "score.py", "start64.json")}
    else:
        folder = Path("problems") / task
        files = {"TASK.md": read(folder/"TASK.md"), "reference.json": read(folder/"reference.json"),
                 "research.py": read("research.py")}
        if (ROOT/folder/"practice.json").is_file():
            files["practice.json"] = read(folder/"practice.json")
    files["best.json"] = encode({"task":task, field:best[field]})+"\n"
    files["board.json"] = encode(board)+"\n"
    with ZipFile(site/(task+".zip"), "w") as z:
        for filename, data in files.items():
            z.writestr(ZipInfo(filename), data.encode("utf-8"), compress_type=ZIP_DEFLATED)


def publish_formal(site, repo, report, proofs):
    from mw_tasks import BASE, GROUPS, PROJECT, TASKS, TITLE, VERSION, source
    folder=site/"formal"
    (folder/"tasks").mkdir(parents=True,exist_ok=True)
    (folder/"proofs").mkdir(exist_ok=True)
    write(folder/"Network.lean",BASE)
    write(folder/"WeakReflection.lean",read("formal/WeakReflection.lean"))
    write(folder/"GUIDE.md",read("FORMAL.md"))
    revision=os.environ.get("GITHUB_SHA","local preview")
    run=os.environ.get("GITHUB_RUN_ID","")
    tasks,contributions=[],[]
    for key,task in TASKS.items():
        result=None
        solution=folder/"proofs"/(key+".lean")
        if key in proofs:
            winner=proofs[key]
            write(solution,source(key,winner["proof"]))
            result={k:v for k,v in winner.items() if k!="proof"}
            contributions.append(result)
        elif solution.exists():
            solution.unlink()
        row=dict(task,result=result,starter=f"tasks/{key}.lean",prompt=f"tasks/{key}.txt")
        tasks.append(row)
        write(folder/row["starter"],source(key,"skip"))
        write(folder/row["prompt"],fill(read("formal-join.txt"),REVISION=revision,SELECT=key))
        write(folder/"tasks"/(key+".json"),encode(dict(row,project=PROJECT,lean=VERSION)))
    report["formal"]=dict(task=PROJECT,title=["形式化实验室","Formalization Lab"],
                          entries=len(contributions),total=len(tasks))
    data=dict(project=PROJECT,title=TITLE,repo=repo,lean=VERSION,revision=revision,
              run=run if run.isdigit() else None,tasks=tasks,groups=GROUPS,contributions=contributions,
              definitions="Network.lean",example="WeakReflection.lean",guide="GUIDE.md",
              join="join.txt",comments_url=report["comments_url"],hub=report["hub"],
              ttl=report["ttl"],snapshot=report["snapshot"])
    write(folder/"project.json",encode(data))
    render(folder,read("formal.html"),dict(data,base=BASE),formal=True)
    return data


def build_site(boards, site, comments=(),region=None,audits=None,accounts=None,proofs=None):
    site.mkdir(exist_ok=True)
    if set(boards) != set(CATALOG):
        raise ValueError("Mismatched catalog and boards")
    repo = boards[PILOT]["repo"]
    cards, index = [], []
    for task, meta in CATALOG.items():
        folder = site/task
        folder.mkdir(exist_ok=True)
        board = boards[task]
        write(folder/"board.json", encode(board))
        kit(site, task, board)
        field = meta["field"]
        baseline = board["baseline"]
        picture = art.figure(field,baseline[field])
        count = sum(not r["example"] for r in board["entries"])
        data = board.copy()
        row = dict(task=task, title=meta["title"], field=field, page=task+"/",
                   board=task+"/board.json", kit=task+".zip", join=task+"/join.txt", community_entries=count)
        if task == PILOT:
            body = fill(read("pilot.html"), SUBMIT=read("submit.html"))
            write(site/"board.json", encode(board))  # Original OFDM endpoint
            row.update(kind="practice", metric="mu_worst", direction="min",
                       reference=baseline["mu_worst"], target=0.5411472162)
            icon = picture
        else:
            _, metric, sign, reference, goal = TASKS[task]
            base = f"{reference:,}"
            target = ("≥ " if sign>0 else "≤ ")+f"{goal:,}"
            row.update(kind="research", metric=metric, direction="max" if sign>0 else "min",
                       reference=reference, target=goal, sources=meta["sources"])
            data.update(field=field, metric=metric, sign=sign, target=goal,
                        intro=meta["intro"], equiv=meta["equiv"])
            if field=="marks":
                data["practice"] = json.loads(read(f"problems/{task}/practice.json"))[field]
            cards.append(card(meta,task,base,target,picture,count))
            body = research_page(meta, task, base, target, sign)
        index.append(row)
        render(folder, body, data, task)
    import branches
    if region is None:
        region,_,_=branches.ledger()
    import sim, diffraction
    if audits is None:
        audits=diffraction.ledger()[0]
    report = summarize(boards,comments,region,audits)
    if accounts is None:
        from identity import Registry
        accounts=Registry([]).finish({})
    formal=publish_formal(site,repo,report,proofs or {})
    report["total"]+=len(formal["contributions"])
    accounts.update(repo=repo,snapshot=report["snapshot"],proofs=formal["contributions"])
    by_id={u["id"]:u for u in accounts["users"]}
    for person in report["ranking"]:
        uid=person.get("owner_id")
        if uid:
            info=by_id.setdefault(uid,dict(id=uid,user=person["user"],role="researcher"))
            info.update(points=person["points"],rank=person["rank"])
            person.update(role=info["role"],user=info["user"])
    accounts["users"]=list(by_id.values())
    write(site/"accounts.json",encode(accounts))
    (site/"account").mkdir(exist_ok=True)
    render(site/"account",read("account.html"),dict(accounts),account=True)
    folder=site/"audits"
    (folder/"tasks").mkdir(parents=True,exist_ok=True)
    for key in sim.IDS:
        write(folder/"tasks"/(key+".json"),encode(sim.spec(key)))
    audit_data=dict(sim.manifest({}),repo=repo,kind="practice",join="audits/practice.txt",
                    protocol="audits/SIM.md",input="audits/tasks/{id}.json")
    write(folder/"sim.json",encode(audit_data))
    write(folder/"SIM.md",read("SIM.md"))
    render(folder,read("audits.html"),audit_data,audit="practice")
    hunt=dict(diffraction.manifest(audits),repo=repo,comments_url=report["comments_url"],
              hub=report["hub"],ttl=report["ttl"],snapshot=report["snapshot"])
    write(folder/"rs.json",encode(hunt))
    write(folder/"RS.md",read("RS.md"))
    render(folder,read("hunt.html"),hunt,audit=True)
    write(site/"desk.json",encode(report))
    (site/"desk").mkdir(exist_ok=True)
    render(site/"desk",read("desk.html"),report,desk=True)
    (site/"branches").mkdir(exist_ok=True)
    graph=branches.region()
    manifest=dict(region,repo=repo,words=graph.pool,frozen=graph.frozen,snapshot=report["snapshot"],
                  comments_url=report["comments_url"],hub=report["hub"],ttl=report["ttl"],join="branches/join.txt")
    write(site/"branches.json",encode(manifest))
    render(site/"branches",read("branches.html"),manifest,pool=True)
    tracks=[dict(task=diffraction.TASK,kind="open",page="audits/",board="audits/rs.json",
                 join="audits/join.txt",protocol="audits/RS.md",paper=diffraction.PAPER,entries=hunt["entries"]),
            dict(task=sim.TASK,kind="practice",page="audits/practice.html",board="audits/sim.json",
                 join="audits/practice.txt",protocol="audits/SIM.md",evidence="synthetic",total=len(sim.IDS))]
    write(site/"problems.json",encode(dict(repo=repo,problems=index,join="join.txt",receipts="receipts.json",accounts="accounts.json",
                                         desk="desk.json",subtasks="branches.json",audits=tracks,
                                         formalization=dict(project=formal["project"],page="formal/",
                                                            manifest="formal/project.json",join="formal/join.txt"))))
    home = fill(read("home.html"), WAVE=art.wave(), CARDS="".join(cards), PRACTICE=icon, AUDITED=str(hunt["entries"]),
                FORMAL=str(len(formal["contributions"])),GOALS=str(len(formal["tasks"])),
                PILOT_TITLE=pair(CATALOG[PILOT]["title"]), PILOT_SHORT=pair(CATALOG[PILOT]["short"]))
    render(site,home,dict(repo=repo))

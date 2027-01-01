"""Render static, relocatable pages and deterministic offline kits."""
from html import escape
import json
import os
from pathlib import Path
import re
import shutil
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

import art
import roadmap
import discovery
import conjectures
import research_tree
from hashlib import sha256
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


AUDIT_PAGES = {
    "practice": ("practice.html","C-MA-001","SIM 练习","SIM practice"),
    "hunt": ("index.html","C-MA-002","衍射","Diffraction"),
    "crb": ("crb.html","C-MA-003","近场阵列","Near-field arrays"),
    "assumptions": ("assumptions.html","C-MA-004","假设审查","Assumption Audit"),
    "senf": ("senf.html","C-MA-006","隐藏旁瓣","Hidden sidelobes"),
    "ris": ("ris.html","C-MA-007","300 GHz RIS","300 GHz RIS"),
    "airy": ("airy.html","C-MA-008","遮挡聚焦","Blockage"),
}


def audit_tabs(active):
    tabs=[]
    for key,(path,code,zh,en) in AUDIT_PAGES.items():
        current=' aria-current="page"' if active==key else ""
        tabs.append(f'<a href="{path}"{current} data-en="{code} · {en}">{code} · {zh}</a>')
    return '<div class="labTabs" role="navigation" aria-label="Model Audits">'+"".join(tabs)+'</div>'


def render(site, body, data, task=None, desk=False, pool=False, audit=False, account=False, formal=False, signal=False, workshop=False,library=False,disco=None,numerical=False,formal_hub=False,tree=False):
    repo = data["repo"]
    revision = os.environ.get("GITHUB_SHA", "local preview (use a published revision for public work)")
    if audit:
        body=audit_tabs(audit)+body
    practice = audit=="practice"
    array = audit=="crb"
    study = audit=="assumptions"
    senf = audit=="senf"
    mirror = audit=="ris"
    shadow = audit=="airy"
    prompt="crb-join.txt" if array else "audit-join.txt" if practice else "hunt-join.txt" if audit else "branch-join.txt" if pool else "join.txt"
    prompt_file=data["join"] if formal else "crb.txt" if array else "practice.txt" if practice else "join.txt"
    if study:
        prompt,prompt_file="assumption-join.txt","assumptions.txt"
    if senf:
        prompt,prompt_file="senf-join.txt","senf.txt"
    if mirror:
        prompt,prompt_file="ris-join.txt","ris.txt"
    if shadow:
        prompt,prompt_file="airy-join.txt","airy.txt"
    energy = signal=="energy"
    if energy:
        prompt,prompt_file="energy-join.txt","energy.txt"
    elif signal:
        prompt,prompt_file="sensing-join.txt","join.txt"
    supports_join = not (account or workshop or library or disco or numerical or formal_hub or tree)
    if supports_join and not formal:
        write(site/prompt_file, fill(read(prompt), SELECT=task or "auto", REVISION=revision))
    if disco=="three":
        prompt_file="three.txt"
    segment="discovery/" if disco else "library/" if library else "signal/" if signal else "formal/" if formal else "audits/" if audit else "branches/" if pool else task+'/' if task else ''
    if disco=="conjecture":
        segment,prompt_file="formal/",data["slug"]+".txt"
    if tree:
        segment="tree/"
    data["join"] = f"{SITE}{segment}{prompt_file}"
    body = body.replace("@JOIN_URL@", data["join"])
    project=bool(task or pool or audit or formal or signal)
    if project:
        pos=body.index("</div>")+6 if body.startswith('<div class="labTabs"') else 0
        body=body[:pos]+"\n<!--research-brief-->\n"+body[pos:]
    if disco=="conjecture":
        title,desc=data["id"]+" · "+data["title"][1],data["summary"][1]
        code=read("formal/open.js")
        if data.get("treeCase"):
            example_js=("formal/"+data["slug"]+".js" if data["treeCase"] in ("CD-008","CD-009","CD-010")
                        else "formal/explore.js")
            code=read("tree-agent.js")+"\n"+read(example_js)+"\n"+code
        theme,nav="disco openTarget",""
    elif disco=="three":
        title,desc="C-CD-003-Three-Output-Sector · Four-point conjecture","Can four directions certify optimal three-output reception over an entire sector?"
        theme,code,nav="disco discovery",read("three/chart.js"),""
    elif disco=="sector":
        title,desc="C-CD-002-Two-Output-Sector · Three-point conjecture","A candidate proof for two-channel array reception over a continuous sector."
        theme,code,nav="disco discovery",read("sector/chart.js"),""
    elif disco:
        lab = disco=="lab"
        title = "Formalization Lab · L-FL-004-Hilbert-Robust-Focusing" if lab else "Cross-Disciplinary Discovery"
        desc = "Explore the connection between quantum fidelity and C-MA-008-Occluded-Robust-Focusing."
        theme = "disco focusLab" if lab else "disco discovery"
        code = "function render(){translate()} render();" if lab else read("discovery/chart.js")
        nav = ""
    elif tree:
        title,desc="Research Tree","Explore open conjectures, proposed subproblems and the verified lemmas that could help."
        theme,code,nav="researchTree",read("tree-agent.js")+"\n"+read("tree.js"),""
    elif library:
        title,desc="L-LR-001-Certificate-Lean-Transfer · Certificate-to-Lean reuse","Plug verified C-SP-001-Error-Sensing-Collision or C-SP-002-Window-Energy-Recovery numerical certificates into one symbolic Lean 4 theorem."
        theme,code="library",read("library-ui.js")
        nav=""
    elif workshop:
        title,desc="Problem Workshop","Suggest, draft, review and publish research questions."
        theme,code="workshop",read("workshop-tree.js")+"\n"+read("workshop.js")
        nav=""
    elif numerical:
        title,desc="Numerical Verification","Numerical search, model audits, finite-data signal recovery and computed bounds."
        theme,code="numerical",read("numerical.js")
        nav=""
    elif formal_hub:
        title,desc="Formalization · Lean 4","Machine-checked Lean 4.36.0 proofs, community lemmas, certificate reuse and Mathlib references."
        theme,code="formalHub",read("numerical.js")
        nav=""
    elif formal:
        title,desc="Formalization Lab",data["title"]+" in Lean 4."
        theme,code="formal",read("formal-ui.js")
        nav=""
    elif account:
        title,desc="Account","Sign in with GitHub, register agents and reproduce verified results."
        theme,code="account",read("account-ui.js")
        nav=""
    elif energy:
        title,desc="C-SP-002-Window-Energy-Recovery · Window energy","Does the finite-data obstruction survive at 90%, 95% and 99% energy concentration?"
        nav='<a href="#method" data-en="Protocol">验算规则</a>'
        theme,code="signal-lab crb ris energy",read("energy-ui.js")
    elif signal:
        title,desc="Signal Processing","C-SP-001-Error-Sensing-Collision · Error Sensing. Can distinct inputs give identical residuals before quantization?"
        nav='<a href="#method" data-en="Protocol">验算规则</a>'
        theme,code="signal-lab crb ris",read("sensing-ui.js")
    elif shadow:
        title,desc="Robust focusing under blockage","Compare common coverage across five obstacle-position estimates on the ETH SENF ray."
        nav='<a href="#method" data-en="Method">验算方法</a>'
        theme,code="audits formal crb ris airy",read("airy-ui.js")
    elif mirror:
        title,desc="300 GHz RIS","Challenge a simulated mirror-beam decision against measured S21 and test its sensitivity."
        nav='<a href="#method" data-en="Method">验算方法</a>'
        theme,code="audits formal crb ris",read("ris-ui.js")
    elif senf:
        title,desc="Hidden sidelobes","Search ETH SENF simulations for sidelobes underestimated by a spherical model."
        nav='<a href="#method" data-en="Method">验算方法</a>'
        theme,code="audits formal crb senf",read("senf-ui.js")
    elif study:
        title,desc="Assumption Audit","Measure the cost of ignoring amplitude or approximating phase."
        nav='<a href="#evidence" data-en="Evidence">证据</a>'
        theme,code="audits formal crb study",read("design-ui.js")
    elif array:
        title,desc="Near-field array audit","Measure the information lost by designing with quadratic phase."
        nav='<a href="#method" data-en="Method">模型与方法</a>'
        theme,code="audits formal crb",read("design-ui.js")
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
        nav = ""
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
        nav = ""
        theme, code = "catalog", read("home.js")
    libraries = []
    if workshop:
        libraries=["account-check.js"]
    elif account:
        libraries=["metrics.js","checks.js","branch-check.js","hunt-check.js","crb-check.js","assumption-check.js","design-check.js","senf-check.js","ris-check.js","airy-check.js","sensing-check.js","energy-check.js","account-check.js"]
    elif task:
        libraries=[metrics]
    elif signal:
        libraries=["energy-check.js" if energy else "sensing-check.js"]
    elif shadow:
        libraries=["airy-check.js"]
    elif mirror:
        libraries=["ris-check.js"]
    elif senf:
        libraries=["senf-check.js"]
    elif array or study:
        libraries=["design-check.js"]
    elif practice:
        libraries=["audit-check.js"]
    elif audit or pool:
        libraries=["sessions.js","hunt-check.js" if audit else "branch-check.js"]
    elif desk or formal:
        libraries=["sessions.js"]
    if mirror or shadow or signal:
        libraries.append("challenge-ui.js")
    if project:
        code+="\n"+read("brief.js")
    page = fill(read("template.html"), TITLE=escape(title), DESCRIPTION=escape(desc),
                BODY=body, CSS=read("lab.css")+"\n"+read("catalog.css")+"\n"+read("desk.css")+"\n"+read("account.css"),
                THEME=theme, ROOT="../" if project or desk or not supports_join else "", NAV=nav,
                CONNECT="connect-src 'self' https://api.github.com; " if desk or pool or audit or account or formal or workshop else "",
                GITHUB=f'href="https://github.com/{repo}"' if repo else "hidden",
                BOARD_DATA=encode(data), COMMON=read("common.js")+("\n"+read("join.js") if supports_join else ""),
                METRICS="\n".join(read(f) for f in libraries), APP=code)
    if disco:
        style=read("discovery/style.css")
        if disco=="three":
            style+="\n"+read("three/style.css")
        if disco=="conjecture":
            style+="\n"+read("formal/open.css")
        page=page.replace("</style>",style+"</style>",1)
    if library:
        page=page.replace("</style>",read("library.css")+"</style>",1)
    if tree:
        page=page.replace("</style>",read("tree.css")+"</style>",1)
    if workshop:
        page=page.replace("</style>",read("workshop.css")+"</style>",1)
    if theme=="catalog":
        page=page.replace("</style>",read("home-map.css")+"</style>",1)
    if formal or audit or signal or disco=="lab":
        page=page.replace("</style>",read("formal.css")+"</style>",1)
    if audit:
        page=page.replace("</style>",read("audits.css")+"</style>",1)
    if pool:
        page=page.replace("</style>",read("branches.css")+"</style>",1)
    if array or study or senf or mirror or shadow or signal:
        page=page.replace("</style>",read("crb.css")+"</style>",1)
    if signal:
        page=page.replace("</style>",read("ris.css")+read("sensing.css")+(read("energy.css") if energy else "")+"</style>",1)
    elif mirror or shadow:
        page=page.replace("</style>",read("ris.css")+(read("airy.css") if shadow else "")+"</style>",1)
    elif senf:
        page=page.replace("</style>",read("senf.css")+"</style>",1)
    elif study or array:
        page=page.replace("</style>",read("design.css")+"</style>",1)
    elif audit and not practice and not array:
        page=page.replace("</style>",read("hunt.css")+"</style>",1)
    page=page.replace("</style>",read("roadmap.css")+"</style>",1)
    filename="three.html" if disco=="three" else "sector.html" if disco=="sector" else "focusing.html" if disco=="lab" else "energy.html" if energy else AUDIT_PAGES[audit][0] if audit else data["page"] if formal else "index.html"
    if disco=="conjecture":
        filename=data["slug"]+".html"
    write(site/filename,page)


def research_page(meta, task, base, target, sign):
    fields = {k.upper(): pair(meta[k]) for k in ("metric","topic","intro","editor","trial","rule","equiv")}
    sources = "".join(f'<a target="_blank" rel="noreferrer" href="{escape(url)}">{escape(label)} ↗</a>'
                      for label,url in meta["sources"])
    return fill(read("research.html"), **fields, TASK=task, NUMBER=meta["number"],
                NAME=pair(meta["title"]), FORMULA=escape(meta["formula"]), BASE=base, TARGET=target,
                SUBMIT=read("submit.html"), SOURCES=sources,
                BRANCH_LINK=' &nbsp; <a class="deskShortcut" href="../branches/index.html" data-en="Try a subtask →">从子任务开始 →</a>' if task=="del16-v1" else "",
                ORDER=pair(["越大越好","higher is better"] if sign>0 else ["越小越好","lower is better"]))


def card(meta, task, base, target, picture, total, prefix=""):
    tag = pair([f"{total} 个社区结果",f"{total} community results"]) if total else ""
    return f"""
    <a class="challenge panel {meta['theme']}" href="{prefix}{task}/index.html">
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


def publish_formal(site, repo, report, proofs, project="mw-v1", targets=()):
    import mw_tasks
    from desk import original_points
    from proof_projects import PRACTICE
    from mw_check import linked_source
    from proof_projects import PROJECTS
    module=PROJECTS[project]
    cr=project=="crb-v1"
    es=project=="es-v1"
    ed=project=="cd-v1"
    prefix="ed" if ed else "es" if es else "crb" if cr else "mw"
    example="EdgesExample.lean" if ed else "SensingReference.lean" if es else "S01Fisher.lean" if cr else "WeakReflection.lean"
    folder=site/"formal"
    (folder/"tasks").mkdir(parents=True,exist_ok=True)
    (folder/"proofs").mkdir(exist_ok=True)
    write(folder/module.DEFS,module.BASE)
    if es:
        for filename in module.REFERENCES:
            write(folder/filename,read("formal/"+filename))
    else:
        write(folder/example,read("formal/"+example))
    write(folder/"GUIDE.md",read("FORMAL.md"))
    revision=os.environ.get("GITHUB_SHA","local preview")
    run=os.environ.get("GITHUB_RUN_ID","")
    def reference(key):
        ref = module.TASKS[key]["reference"]
        name = ref["file"]
        lines = read("formal/"+name).splitlines()
        line = next(i for i,s in enumerate(lines,1) if s.startswith("theorem "+ref["theorem"]+" "))
        commit = revision if re.fullmatch("[0-9a-f]{40}",revision) else "main"
        return dict(ref,line=line,url=f"https://github.com/{repo}/blob/{commit}/formal/{name}#L{line}")
    def prompt(key):
        context = ""
        if es:
            context = (f"C-SP-001-Error-Sensing-Collision · {SITE}signal/THM3.zh.md\n"
                       "Solve the fixed Std statement only. The Mathlib modules provide context.")
            if key != "auto":
                ref = reference(key)
                context += f"\nRelated analytic theorem · {ref['theorem']} · {ref['url']}"
        if ed:
            context=(f"L-CD-004-RF-Chain-Gap · {SITE}formal/chains.html\n"
                     f"L-CD-005-Sampling-Phase-Transition · {SITE}formal/sampling.html\n"
                     "Solve the fixed Std statement only. See formal/WirelessMathlib/ConjectureEdges.lean.")
        if key!="auto":
            context+=("\nPractice. No Original points." if key in PRACTICE else
                      f"\nFirst proof · {original_points(key)} Original points.")
        defs=("WirelessMathlib/" if cr or es or ed else "")+module.DEFS
        return fill(read("formal-join.txt"),REVISION=revision,SELECT=key,DEFS=defs,
                    CONTEXT=context,
                    TITLE=module.TITLE,MANIFEST=module.MANIFEST,PROJECT=project)
    write(folder/module.JOIN,prompt("auto"))
    tasks,contributions=[],[]
    for key,task in module.TASKS.items():
        result=None
        solution=folder/"proofs"/(key+".lean")
        if key in proofs:
            winner=proofs[key]
            write(solution,linked_source(key,winner["proof"],proofs))
            result=dict({k:v for k,v in winner.items() if k!="proof"},practice=key in PRACTICE,original_points=original_points(key))
            contributions.append(result)
        elif solution.exists():
            solution.unlink()
        row=dict(task,result=result,practice=key in PRACTICE,original_points=original_points(key),
                 starter=f"tasks/{key}.lean",prompt=f"tasks/{key}.txt")
        if ed:
            row["tree_nodes"]=[k for k,n in research_tree.registry().items() if key in n["prerequisites"]]
        if es:
            row["reference"]=reference(key)
        tasks.append(row)
        write(folder/row["starter"],module.source(key,"skip"))
        write(folder/row["prompt"],prompt(key))
        write(folder/"tasks"/(key+".json"),encode(dict(row,project=project,lean=mw_tasks.VERSION)))
    report["cd_lab" if ed else "es_lab" if es else "crb_lab" if cr else "formal"]=dict(task=project,page=module.PAGE,
        title=["猜想前置引理 · Lean","L-CD-004/005 lemmas · Lean"] if ed else ["误差感知 · Lean","Error Sensing · Lean"] if es else ["近场定位","Near-field CRB"] if cr else ["微波网络","Microwave networks"],
        entries=len(contributions),total=len(tasks))
    data=dict(project=project,title=module.TITLE,repo=repo,lean=mw_tasks.VERSION,revision=revision,
              run=run if run.isdigit() else None,tasks=tasks,groups=module.GROUPS,contributions=contributions,
              definitions=module.DEFS,example=example,guide="GUIDE.md",page=module.PAGE,
              join=module.JOIN,comments_url=report["comments_url"],hub=report["hub"],
              ttl=report["ttl"],snapshot=report["snapshot"])
    if es:
        data["library"]="library/index.json"
        data.update(audit="../signal/sp-001.json",protocol="../signal/THM3.zh.md",
                    reference_modules=list(module.REFERENCES),reference_workflow="sensing-lean.yml",reference_dependencies="Mathlib v4.36.0")
    if ed:
        data.update(library="library/index.json",research_tree="tree/index.json")
    if cr:
        data.update(audit="../audits/crb.json",protocol="../audits/DESIGN.md")
    data["reference_projects"]=([conjecture_route(r) for r in targets
                                 if r.get("research_tree",{}).get("root") in ("CD-004","CD-005")]
                                if ed else [discovery.LINKS,discovery.SECTOR])
    write(folder/module.MANIFEST,encode(data))
    active='aria-current="page"'
    body=fill(read("formal.html"),FOCUS="",CR=active if cr else "",MW="" if cr or es or ed else active,ES=active if es else "",ED=active if ed else "",
              HERO=read(prefix+"-hero.html"),SCOPE=read(prefix+"-scope.html"),
              CITATIONS=read(prefix+"-citations.html"))
    steps=roadmap.PROOF_STEPS[data["project"]]
    if len(steps)!=len(data["groups"]):
        raise ValueError("Missing proof group context for "+data["project"])
    render(folder,body,dict(data,base=module.BASE,proofSteps=steps),formal=True)
    return data



def conjecture_route(record):
    keys=(*conjectures.links(record["id"]), "proven", "submissions", "verification", "research_tree")
    return {k:record[k] for k in keys if k in record}


def target_cards(targets):
    cards=[]
    for spec in targets:
        key=spec["id"]
        tree=spec.get("research_tree")
        tag=pair(("只读 · 命题检查","Read-only · Statement"))
        meta=spec["module"]+".lean"
        link=pair(("查看命题 →","Read statement →"))
        if tree:
            count=f'{tree["verified_targets"]}/{tree["total_targets"]}'
            tag=pair(("原题已证","Root proved")) if spec["proven"] else pair((
                f'原题首解 {spec["points"]} 分',f'Root · {spec["points"]} pts'))
            meta=pair((f"已证目标 {count}",f"{count} goals verified"))
            link=pair(("原题与研究树 →","Problem & tree →"))
        cards.append(f"""<a class="catCard" href="../{spec['page']}">
          <div class="catTop"><span class="catCode">{key}</span>
            <span class="badge {'conjecture' if tree else 'ref'}">{tag}</span></div>
          <strong>{pair(spec['title'])}</strong>
          <p>{pair(spec['summary'])}</p>
          <div class="catFoot"><span>{meta}</span>{link}</div>
        </a>""")
    return "".join(cards)


def target_figure(key):
    example=conjectures.TARGETS[key].get("example")
    if example:
        headers="".join(f'<th scope="col">{pair(col)}</th>' for col in example["columns"])
        rows="".join("<tr>"+"".join(f"<td>{escape(str(cell))}</td>" for cell in row)+"</tr>"
                     for row in example["rows"])
        return (f'<table class="openExample"><caption>{pair(example["caption"])}</caption>'
                f'<thead><tr>{headers}</tr></thead><tbody>{rows}</tbody></table>'
                f'<small>{pair(example["note"])}</small>')
    if key=="L-CD-004-RF-Chain-Gap":
        rows=[(("连续覆盖","Contiguous"),"band","1×"),(("等宽分离","Separated"),"band split","2×")]
        note=("示意图 · 总宽相同。数字为额外链数主项的预测比例，分别取 ν = 0 和 ν = 1。",
              "Illustration · Same total width. Predicted leading excess for ν = 0 and ν = 1, relative to the contiguous case.")
    elif key=="L-CD-005-Sampling-Phase-Transition":
        rows=[(("窄带侧","Narrower side"),"short","S × B"),(("宽带侧","Wider side"),"long","≈ 3S × B/3")]
        note=("示意图 · 宽度为采样点数，高度为每点位数。面积表示相同的比特预算。",
              "Illustration · Width shows samples and height shows bits per sample. Equal area represents the same budget.")
    else:
        raise ValueError("Missing illustration for "+key)
    bars=""
    for name,style,value in rows:
        blocks="<i></i>"*(2 if key=="L-CD-004-RF-Chain-Gap" else 1)
        bars+=f'<div>{pair(name)}<span class="measure {style}" aria-hidden="true">{blocks}</span><b>{value}</b></div>'
    return bars+"<small>"+pair(note)+"</small>"


def tree_summary(tree,case):
    pts=[p for p in tree["proof_targets"].values() if p["root"]==case]
    root=tree["proof_targets"][case]
    return dict(root=case,manifest="tree/index.json",page=root["page"],brief=root["brief"],
                starter=root["starter"],basis=root["basis"],proof=root["proof"],
                verified_targets=sum(bool(p["proof"]) for p in pts),total_targets=len(pts),
                open_targets=[p["id"] for p in pts if not p["proof"]])


def target_progress(tree,case):
    targets=tree["proof_targets"]
    root=targets[case]
    joins=[pt for pt in targets.values() if pt["root"]==case and pt["kind"]=="join"]
    steps=[(root,("原题","Root"),("已证","Verified") if root["proof"] else
            (f'待证 · {root["points"]} 分',f'Open · {root["points"]} pts'))]
    if joins:
        count=f'{sum(bool(j["proof"]) for j in joins)}/{len(joins)}'
        steps.append((targets[case+"-JOIN"],("组合条件","Implications"),(f"已证 {count}",f"{count} verified")))
    if case+"-JOINT" in targets:
        joint=targets[case+"-JOINT"]
        steps.append((joint,("同一组参数","Shared witness"),("已证","Verified") if joint["proof"] else ("待证","Open")))
    else:
        branches={
            "CD-008":[("-A",("电路方程","Circuit")),("-B",("三维刚性","Rigidity")),
                      ("-C",("充分性","Sufficiency")),("-D",("必要性","Necessity"))],
            "CD-009":[("-A",("可靠性校准","Calibration")),("-B",("可达预算","Achievability")),
                      ("-C",("必要预算","Converse"))],
            "CD-010":[("-A",("硬件表示","Hardware")),("-B",("局部展开","Expansion")),
                      ("-C",("秩与独立性","Rank geometry")),("-D",("最优误差","Approximation"))],
        }.get(case,[("-U",("可行上界","Upper bound")),("-L",("必要下界","Lower bound"))])
        for suffix,name in branches:
            branch=targets[case+suffix]
            steps.append((branch,name,("已证","Verified") if branch["proof"] else ("待证","Open")))
    links="".join(f'<a href="../{pt["page"].replace("&","&amp;")}"><small>{pair(title)}</small>'
                  f'<strong>{pair(state)} ↗</strong></a>' for pt,title,state in steps)
    note=(("组合条件说明如何从前提推出结论。三支各自选参数，仍无法保证同一组参数对三支都有效。",
           "A proved implication still needs its premises. Separate choices on three branches may not give a common witness.")
          if case=="CD-005" else
          ("上界需要给出可行设计，下界要覆盖所有可行设计。组合条件单独验收。",
           "The upper bound needs a feasible design. The lower bound must cover every design. Implications are checked separately."))
    if case=="CD-008":
        note=("可从 A2 的端口等式或 C31 的矩阵相容性开始。四条路线均为待检验的拆分提案，组合条件与原题分别验收。",
              "Start with A2 on port balance or C31 on compatibility. All four branches are proposals. Implications and the root are verified separately.")
    elif case=="CD-009":
        note=("可从 A1 的分布函数连续性、B11 的有限选择或 B22 的取整练习开始。每个目标独立验算。组合条件通过后，前提仍需证明。",
              "Try A1 on CDF continuity, B11 on finite selection or B22 on rounding. Each target is checked separately. A verified implication still needs its premises.")
    elif case=="CD-010":
        note=("初次参与可以试 B2 的零幅度等式或 A11 的秩上限。想做计分题可从 C11 的时延相位秩开始。组合条件与原题独立验收。",
              "Start with B2 on zero amplitude or A11 on the rank cap. For a scored task, try C11 on phase rank. Implications and the root are checked separately.")
    return '<div class="openProgress">'+links+'</div><div class="openNote">'+pair(note)+'</div>'


def publish_targets(site,repo,revision,tree):
    """Derive the scored root's metadata from the same receipts as its tree."""
    records=[]
    for key,spec in conjectures.TARGETS.items():
        route=conjectures.links(key)
        src=read(route["statement"])
        write(site/route["statement"],src)
        digest=sha256((site/route["statement"]).read_bytes()).hexdigest()
        record={**route,**spec,"revision":revision,"version":1,"lean":"4.36.0","mathlib":discovery.MATHLIB,
                "proven":False,"verification":"statement_typecheck_only","submissions":False,
                "sha256":{route["statement"]:digest},"languages":["zh","en"]}
        case=next((k for k,v in research_tree.ROOTS.items() if v==key),None)
        mode="Read-only Lean conjecture"
        protocol=("Return findings to the participant. No public posts, claims, submissions, points\n"
                  "or account changes are authorized by this brief.")
        if case:
            pt=tree["proof_targets"][case]
            verified=bool(pt["proof"])
            record.update(research_tree=tree_summary(tree,case),points=pt["points"],proven=verified,
                          status="verified" if verified else "open_conjecture",submissions=not verified,
                          verification=tree["rules"]["verification"])
            mode="Verified Lean root" if verified else "Scored Lean conjecture"
            protocol=(f'Root proof target · {case} · {pt["status"]} · {pt["points"]} Original points\n'
                      f'Proof brief · {SITE}{pt["brief"]}\nTree · {SITE}tree/index.json\n')
            if verified:
                protocol+=f'Verified proof · {SITE}{pt["proof"]["proof"]}\nInspect the proof. Do not resubmit.'
            else:
                protocol+=(f'Check the current status and basis, then follow the root proof brief.\n'
                           f'Local check · python -I tree_proofs.py check {case} proof.txt\n'
                           'A public submission needs explicit permission and a successful local check.\n'
                           'A proof of a conditional join alone does not establish the root.')
        records.append(record)
        write(site/route["manifest"],encode(record))
        work=("Inspect the accepted proof and summarize its assumptions and conclusion." if record["proven"] else
              "Work locally on a proof or disproof, or report a precise unresolved subgoal and assumptions.")
        write(site/route["join"],fill(read("formal/open.txt"),WORK=work,
            ID=key,MODE=mode,PROTOCOL=protocol,REVISION=revision,PAGE=route["page"],MANIFEST=route["manifest"],
            SOURCE=route["statement"],DIGEST=digest,MATHLIB=discovery.MATHLIB,TARGET=spec["target"],
            MODEL="\n".join(f"- {row[1]}. {row[3]}" for row in spec["model"]),
            TITLE=spec["title"][1],SUMMARY=spec["summary"][1],FORMULA=spec["formula"],
            CLAIM=spec["claim"][1],BOUNDARY=spec["boundary"][1]))
        definition=src[src.index("def Conjecture : Prop"):].split("\nend ",1)[0].strip()
        model="".join(f"<dt>{pair(row[:2])}</dt><dd>{pair(row[2:])}</dd>" for row in spec["model"])
        related="".join(f'<a href="../{p}">{label} →</a>' for label,p in spec["related"])
        track_link=""
        if case:
            track_link=f'<a class="btn rtBtn" href="../{pt["page"]}" data-en="Research Tree →">研究树与证明 →</a>'
            if case=="CD-008":
                track_link+=('<a href="../tree/index.html?node=CD-008-A2" data-en="A2 · Practice →">A2 · 入门练习 →</a>'
                             '<a href="MiLACTree.lean">MiLACTree.lean ↗</a>')
            elif case=="CD-009":
                track_link+=('<a href="../tree/index.html?node=CD-009-A1" data-en="A1 · Practice →">A1 · 入门练习 →</a>'
                             '<a href="ISACTree.lean">ISACTree.lean ↗</a>')
            elif case=="CD-010":
                track_link+=('<a href="../tree/index.html?node=CD-010-B2" data-en="B2 · Practice →">B2 · 入门练习 →</a>'
                             '<a href="AirCalibrationTree.lean">AirCalibrationTree.lean ↗</a>')
            else:
                track_link+='<a href="edges.html" data-en="Prerequisite lemmas →">前置引理 →</a>'
            hero_agent='<button class="btn agentBtn" id="copyPromptTop" type="button" data-en="Copy Agent prompt">一键复制 Agent 提示词</button>'
            copy_zh,copy_en="一键复制 Agent 提示词","Copy Agent prompt"
            agent_note='<p>'+pair(("原题已有验收记录。此提示词仅用于阅读证明。","This root is verified. The prompt is for inspecting the accepted proof.") if verified else
                                  ("此提示词针对原题。要做子题或组合条件，请在研究树选择对应目标。每个目标单独验算，计分题的首个有效证明获得原创分。公开投稿须经本人授权。",
                                   "This prompt targets the root. Choose a subproblem or an implication in the tree for its own brief. The first verified proof of a scored goal earns Original points. Public posting requires permission."))+'</p>'
        else:
            hero_agent='<a href="#agents" data-en="Agent brief ↓">Agent 指令 ↓</a>'
            copy_zh,copy_en="复制 Agent 链接","Copy agent link"
            agent_note='<p data-en="The file defines a proposition. CI checks its type and dependencies only. The conjecture remains open. No scoring or automated submissions.">文件用 Prop 定义猜想。CI 只检查类型和依赖，命题本身仍待证明。本题不计分，未开放自动投稿。</p>'
        sources="".join(f'<li><a href="{escape(url)}">{escape(title)} ↗</a></li>' for title,url in spec["sources"])
        formula=escape(spec["formula"])
        if case in ("CD-009", "CD-010"):
            formula=fill(read("formal/"+spec["slug"]+"-formula.html"),LABEL=formula)
        body=fill(read("formal/open.html"),
            ID=key,TITLE=pair(spec["title"]),QUESTION=pair(spec["question"]),CONTEXT=pair(spec["context"]),
            STATUS=pair(("已验收 · Lean 4","Verified · Lean 4") if record["proven"] else
                        ("研究树 · Lean 4","Research Tree · Lean 4") if case else ("只读命题 · Lean 4","Read-only · Lean 4")),
            BADGE=pair(("已证明","Proved") if record["proven"] else ("尚未证明","Unproved")),
            PROGRESS=target_progress(tree,case) if case else "",
            EXAMPLE=read("formal/"+spec["slug"]+"-example.html") if case else "",
            FORMULA=formula,CLAIM=pair(spec["claim"]),BOUNDARY=pair(spec["boundary"]),
            DIAGRAM=target_figure(key),MODEL=model,FIELD=pair(spec["bridge"][:2]),BRIDGE=pair(spec["bridge"][2:]),
            RELATED=related,TRACK_LINK=track_link,HERO_AGENT=hero_agent,AGENT_NOTE=agent_note,
            COPY_ZH=copy_zh,COPY_EN=copy_en,SOURCES=sources,STEM=spec["slug"],FILE=Path(route["statement"]).name,
            TARGET=spec["target"],DEFINITION=escape(definition))
        render_data=dict(repo=repo or REPO,id=key,slug=spec["slug"],title=spec["title"],summary=spec["summary"],
                         treeCase=case,proven=record["proven"])
        if case:
            render_data.update(treeBrief=f"{SITE}tree/{case}.txt",treeIndex=f"{SITE}tree/index.json")
        render(site/"formal",body,render_data,disco="conjecture")
    return records


def publish_tree(site, data, tree_wins=None):
    import tree_packages
    import tree_proofs
    folder=site/"tree"
    starters=folder/"starters"
    proofs_dir=folder/"proofs"
    starters.mkdir(parents=True,exist_ok=True)
    proofs_dir.mkdir(parents=True,exist_ok=True)
    for source in ({r["tree_source"] for r in data["roots"].values()} |
                   {s for r in data["roots"].values() for s in r.get("extra_tree_sources", [])}):
        write(site/source,read(source))
    for source, expected in data["sha256"].items():
        if sha256((site/source).read_bytes()).hexdigest()!=expected:
            raise ValueError("Research Tree source mismatch for "+source)
    for tid in tree_proofs.TARGETS:
        write(starters/(tid+".lean"),tree_proofs.starter(tid))
        target_file=proofs_dir/(tid+".lean")
        win=(tree_wins or {}).get(tid)
        if win:
            text = (tree_packages.proof_stub(tid, win)
                    if win.get("verification") == "multi_module_package"
                    else tree_proofs.source(tid, win["proof"]))
            write(target_file, text)
        elif target_file.exists():
            target_file.unlink()
    write(folder/"index.json",encode(data))
    write(folder/"join.txt",research_tree.brief(data,None,SITE))
    for key,pt in data["proof_targets"].items():
        write(site/pt["brief"],research_tree.brief(data,key,SITE))
    render(folder,read("tree.html"),dict(data),tree=True)


def publish_discovery(site,repo,revision):
    graph, examples = discovery.publish(site,revision)
    folder = site/"discovery"
    write(folder/"join.txt",fill(read("discovery/join.txt"),REVISION=revision))
    render(folder,read("discovery/index.html"),dict(repo=repo or REPO,profiles=examples),disco="case")
    folder = site/"formal"
    cards, jumps = [], []
    for row in graph["results"]:
        name = row["id"]
        jumps.append(f'<a href="#{name}">{name}</a>')
        deps = "".join(f'<a href="#{key}">{key}</a>' for key in row["uses"])
        if deps:
            deps=pair(("引用的导出定理","Uses exported results"))+deps
        base = f"https://github.com/{repo or REPO}/blob/{revision}/formal/RobustFocusing.lean"
        src = f'{base}#L{row["line"]}'
        cards.append(f"""<section class="cdPanel cdProof" id="{name}">
 <h2>{name}</h2><p>{pair(row["summary"])}</p><pre>{escape(row["statement"])}</pre>
 <div class="cdLinks">{deps}<a href="{src}">{pair(("查看证明 ↗","Proof source ↗"))}</a></div>
</section>""")
    tabs = fill(read("formal.html").split('<div class="proofLinks">')[0],MW="",CR="",ES="",ED="",FOCUS='aria-current="page"')
    body = fill(read("discovery/lab.html"),TABS=tabs,JUMPS="".join(jumps),RESULTS="".join(cards))
    write(folder/"focusing.json",encode(graph))
    render(folder,body,dict(repo=repo),disco="lab")
    return graph


def build_site(boards, site, comments=(),region=None,audits=None,accounts=None,proofs=None,reversals=None,studies=None,scans=None,mirrors=None,shadows=None,signals=None,energies=None,receipts=None,designs=None,transfers=None,tree_proofs=None):
    site.mkdir(exist_ok=True)
    if set(boards) != set(CATALOG):
        raise ValueError("Mismatched catalog and boards")
    repo = boards[PILOT]["repo"]
    cards, num_cards, index = [], [], []
    for task, meta in CATALOG.items():
        folder = site/task
        folder.mkdir(exist_ok=True)
        board = boards[task]
        write(folder/"board.json", encode(board))
        kit(site, task, board)
        write(folder/"TASK.md",read("TASK.md" if task==PILOT else Path("problems")/task/"TASK.md"))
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
            num_cards.append(card(meta,task,base,target,picture,count,"../"))
            body = research_page(meta, task, base, target, sign)
        index.append(row)
        render(folder, body, data, task)
    import branches
    if region is None:
        region,_,_=branches.ledger()
    import sim, diffraction
    if audits is None:
        audits=diffraction.ledger()[0]
    import library
    certs=library.sources(signals or [],energies or [])
    transfers=transfers or {}
    report = summarize(boards,comments,region,audits,proofs,certs,transfers,tree_proofs)
    folder=site/"library"
    folder.mkdir(exist_ok=True)
    book=library.manifest(certs,transfers,proofs or {},repo,os.environ.get("GITHUB_SHA","local"))
    graph = publish_discovery(site,repo,book["revision"])
    sector=discovery.publish_sector(site,book["revision"])
    three,bounds=discovery.publish_three(site,book["revision"])
    tree, book["research_tree"]=research_tree.manifest(
        book,(accounts or {}).get("workshop",dict(threads=[])),tree_proofs)
    targets=publish_targets(site,repo,book["revision"],tree)
    publish_tree(site,tree,tree_proofs)
    book["discoveries"]=[graph,sector,three,*targets]
    write(site/sector["manifest"],encode(sector))
    write(site/sector["join"],fill(read("sector/sector.txt"),REVISION=sector["revision"]))
    ref=sector["revision"] if re.fullmatch("[0-9a-f]{40}",sector["revision"]) else "main"
    render(site/"discovery",fill(read("sector/index.html"),REV=ref),dict(repo=repo or REPO),disco="sector")
    write(site/three["manifest"],encode(three))
    write(site/three["join"],fill(read("three/three.txt"),REVISION=three["revision"]))
    render(site/"discovery",fill(read("three/index.html"),REV=ref),dict(repo=repo or REPO,bounds=bounds),disco="three")
    book["awards"]=[dict(a,owner_id=p["owner_id"],user=p["user"])
                    for p in report["ranking"] for a in p["awards"] if a["task"]==library.PROJECT]
    # A repeated local build must not leave withdrawn evidence at an old URL.
    live_files={row["sha256"]+".json" for row in [*book["references"],*book["certificates"]]}
    live_files.update(k+".lean" for k in transfers)
    for path in folder.iterdir():
        if re.fullmatch(r"[0-9a-f]{64}\.json|(?:Example)?LR[0-9]{2}\.lean",path.name) and path.name not in live_files:
            path.unlink()
    for row in [*book["references"],*book["certificates"]]:
        write(folder/(row["sha256"]+".json"),encode(row))
    for row in book["references"]:
        write(folder/("Example"+row["candidate"]["case"]+".lean"),library.demo(row))
    for key,proof in transfers.items():
        write(folder/(key+".lean"),library.lean(certs[proof["source"]],proof["proof"]))
    write(folder/"index.json",encode(book))
    write(folder/"LIBRARY.md",read("LIBRARY.md"))
    write(folder/"join.txt",fill(read("library-join.txt"),REVISION=book["revision"]))
    render(folder,read("library.html"),dict(book),library=True)
    report["library"]=dict(transfers=len(transfers),certificates=len(certs),manifest="library/index.json")
    report["total"]+=len(transfers)
    if accounts is None:
        from identity import Registry
        accounts=Registry([]).finish({})
    formal=publish_formal(site,repo,report,proofs or {})
    cr_lab=publish_formal(site,repo,report,proofs or {},"crb-v1")
    es_lab=publish_formal(site,repo,report,proofs or {},"es-v1")
    cd_lab=publish_formal(site,repo,report,proofs or {},"cd-v1",targets)
    contributions=formal["contributions"]+cr_lab["contributions"]+es_lab["contributions"]+cd_lab["contributions"]
    import crb,assumptions,design_loss
    old_crb=dict(crb.manifest(reversals or []),archived=True)
    old_study=dict(assumptions.manifest(studies or []),archived=True)
    def design_board(task,history):
        return dict(design_loss.manifest(task,designs or [],history or []),repo=repo,revision=cr_lab["revision"])
    audit_crb=design_board("crb-design-v2",reversals)
    report["array_audit"]=dict(task=audit_crb["task"],title=["波前设计损失","Wavefront design loss"],
                                entries=len(audit_crb["records"]),archived=len(old_crb["records"]),tracks=sum(bool(x["best"]) for x in audit_crb["cases"]))
    study=design_board("nf-design-v2",studies)
    report["assumptions"]=dict(task=study["task"],archived=len(old_study["records"]),title=["近场简化损失","Approximation loss"],
                                entries=len(study["records"]),total=len(study["cases"]),
                                tracks=sum(bool(row["best"]) for row in study["cases"]))
    report["total"]+=sum(len(b["records"]) for b in (old_crb,old_study,audit_crb,study))+len(contributions)
    import sidelobes
    scan=dict(sidelobes.manifest(scans or []),repo=repo,revision=cr_lab["revision"])
    report["senf"]=dict(task=scan["task"],title=["隐藏旁瓣","Hidden sidelobes"],
                        entries=len(scan["records"]),total=len(scan["cases"]),
                        tracks=sum(bool(row["best"]) for row in scan["cases"]))
    report["total"]+=len(scan["records"])
    import ris
    mirror=dict(ris.manifest(mirrors or []),repo=repo,revision=cr_lab["revision"])
    report["ris"]=dict(task=ris.TASK,title=["300 GHz 镜像波束","300 GHz mirror beam"],
                       entries=len(mirror["records"]),tracks=len({r["case"] for r in mirror["records"]}),
                       cases=len(mirror["limits"]),contributors=len({r["owner_id"] for r in mirror["records"]}))
    report["total"]+=len(mirror["records"])
    import airy
    shadow=dict(airy.manifest(shadows or []),repo=repo,revision=cr_lab["revision"])
    report["airy"]=dict(task=airy.TASK,title=["遮挡下的鲁棒聚焦","Robust focusing under blockage"],
                        entries=len(shadow["records"]),tracks=len({r["case"] for r in shadow["records"]}),
                        cases=len(shadow["limits"]),contributors=len({r["owner_id"] for r in shadow["records"]}))
    report["total"]+=len(shadow["records"])
    import sensing
    sp=dict(sensing.manifest(signals or []),repo=repo,revision=cr_lab["revision"])
    sp["formalization"]="formal/sensing.json"
    sp["library"]=dict(manifest="library/index.json",goal="LR01",case="B09")
    report["signal"]=dict(task=sensing.TASK,title=["C-SP-001-Error-Sensing-Collision · 误差感知","C-SP-001-Error-Sensing-Collision · Error Sensing"],
                          entries=len(sp["records"]),tracks=len({r["case"] for r in sp["records"]}),
                          cases=len(sp["limits"]),contributors=len({r["owner_id"] for r in sp["records"]}))
    report["total"]+=len(sp["records"])
    import window_energy
    win=dict(window_energy.manifest(energies or []),repo=repo,revision=cr_lab["revision"])
    win["library"]=dict(manifest="library/index.json",goal="LR01",case="E99R")
    report["energy"]=dict(task=win["task"],title=["C-SP-002-Window-Energy-Recovery · 窗口能量","C-SP-002-Window-Energy-Recovery · Window energy"],
                          entries=len(win["records"]),tracks=len({r["case"] for r in win["records"]}),
                          cases=len(win["limits"]),contributors=len({r["owner_id"] for r in win["records"]}))
    report["total"]+=len(win["records"])
    import tree_proofs as tp_mod
    def _tree_record(tid, row):
        rec = dict(id=tid, task=tp_mod.PROJECT, issue=row.get("issue"), owner_id=row["owner_id"],
                   user=row["user"], agent=row.get("agent"), digest=row["digest"],
                   axioms=row.get("axioms", []), points=tp_mod.POINTS[tid],
                   verification=row.get("verification", "lean_mathlib_sandbox"))
        if row.get("package"):
            rec.update(package=row["package"], package_path=row["package_path"])
            if row.get("pr") is not None:
                rec["pr"] = row["pr"]
        return rec
    tree_proof_records=[_tree_record(tid, row)
                        for tid,row in sorted((tree_proofs or {}).items(),key=lambda kv:(kv[1]["issue"] if kv[1].get("issue") is not None else float("inf"), kv[0]))]
    report["total"]+=len(tree_proof_records)
    accounts.update(repo=repo,snapshot=report["snapshot"],proofs=contributions,transfers=list(book["results"].values()),tree_proofs=tree_proof_records)
    by_id={u["id"]:u for u in accounts["users"]}
    for person in report["ranking"]:
        uid=person.get("owner_id")
        if uid:
            info=by_id.setdefault(uid,dict(id=uid,user=person["user"],role="researcher"))
            info.update(points=person["points"],rank=person["rank"],breakdown=person["breakdown"])
            person.update(role=info["role"],user=info["user"])
    accounts["users"]=list(by_id.values())
    editorial=accounts.pop("workshop",dict(suggestions=[],threads=[]))
    write(site/"accounts.json",encode(accounts))
    (site/"account").mkdir(exist_ok=True)
    from proof_projects import PROJECTS
    # Static display labels stay on the account page, independent of sign-in refreshes.
    proof_labels={key:dict(title=task["title"],page=project.PAGE)
                  for project in PROJECTS.values() for key,task in project.TASKS.items()}
    tree_labels={tid:dict(title=list(row["title"]),node=row["node"],points=row["points"],
                          page=tree["proof_targets"][tid]["page"])
                 for tid,row in tp_mod.TARGETS.items()}
    task_codes={k:v["code"] for k,v in roadmap.BRIEFS.items()}
    render(site/"account",read("account.html"),
           dict(accounts,proofLabels=proof_labels,treeLabels=tree_labels,taskCodes=task_codes),account=True)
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
    render(folder,read("hunt.html"),hunt,audit="hunt")
    for filename in ("CRB.md","ASSUMPTIONS.md","DESIGN.md"):
        write(folder/filename,read(filename))
    write(folder/"crb-v1.json",encode(old_crb))
    write(folder/"assumptions-v1.json",encode(old_study))
    (folder/"assumptions").mkdir(exist_ok=True)
    for row in old_study["cases"]:
        write(site/row["spec"],encode(dict(row,archived=True,task=old_study["task"])))
        write(site/row["prompt"],"Archived. Do not post. Read "+SITE+"audits/assumptions.txt for v2 at https://github.com/"+REPO+".git")
    (folder/"design").mkdir(exist_ok=True)
    for key,book,agent in (("crb",audit_crb,"crb-join.txt"),("assumptions",study,"assumption-join.txt")):
        write(folder/(key+".json"),encode(book))
        for row in book["cases"]:
            write(site/row["spec"],encode(dict(row,task=book["task"],protocol=book["protocol"],revision=book["revision"])))
            write(site/row["prompt"],fill(read(agent),SELECT=row["id"],REVISION=book["revision"]))
        render(folder,read("design.html"),dict(book),audit=key)
    write(folder/"SENF.md",read("SENF.md"))
    write(folder/"senf.json",encode(scan))
    (folder/"senf").mkdir(exist_ok=True)
    for row in scan["cases"]:
        write(site/row["prompt"],fill(read("senf-join.txt"),SELECT=row["id"],REVISION=scan["revision"]))
    render(folder,read("senf.html"),dict(scan),audit="senf")
    write(folder/"RIS.md",read("RIS.md"))
    write(folder/"ris.json",encode(mirror))
    (folder/"ris-slice.json").write_bytes(ris.raw)
    for role,path in mirror["roles"].items():
        write(site/path,fill(read("ris-join.txt"),SELECT=role,REVISION=mirror["revision"]))
    render(folder,read("ris.html"),dict(mirror,slice=ris.DATA),audit="ris")
    write(folder/"AIRY.md",read("AIRY.md"))
    shadow["discoveries"]=[discovery.LINKS]
    write(folder/"airy.json",encode(shadow))
    (folder/"airy-metrics.json").write_bytes(airy.raw)
    for role,path in shadow["roles"].items():
        write(site/path,fill(read("airy-join.txt"),SELECT=role,REVISION=shadow["revision"]))
    render(folder,read("airy.html"),dict(shadow,grid=airy.DATA),audit="airy")
    section=site/"signal"
    section.mkdir(exist_ok=True)
    write(section/"SENSING.md",read("SENSING.md"))
    write(section/"THM3.zh.md",read("THM3.zh.md"))
    write(section/"sp-001.json",encode(sp))
    for role,path in sp["roles"].items():
        write(site/path,fill(read("sensing-join.txt"),SELECT=role,REVISION=sp["revision"]))
    render(section,read("sensing.html"),dict(sp),signal=True)
    write(section/"sp-002.json",encode(win))
    write(section/"ENERGY.md",read("ENERGY.md"))
    for role,path in win["roles"].items():
        write(site/path,fill(read("energy-join.txt"),SELECT=role,REVISION=win["revision"]))
    for case,path in win["prompts"].items():
        write(site/path,fill(read("energy-join.txt"),SELECT="auto --case "+case,REVISION=win["revision"]))
    render(section,read("energy.html"),dict(win),signal="energy")
    write(site/"desk.json",encode(report))
    (site/"desk").mkdir(exist_ok=True)
    render(site/"desk",read("desk.html"),report,desk=True)
    (site/"branches").mkdir(exist_ok=True)
    write(site/"branches"/"BRANCHES.md",read("BRANCHES.md").replace(
        "](problems/del16-v1/reference.json)",f"](https://github.com/{repo}/blob/main/problems/del16-v1/reference.json)"))
    graph=branches.region()
    manifest=dict(region,repo=repo,words=graph.pool,frozen=graph.frozen,snapshot=report["snapshot"],
                  comments_url=report["comments_url"],hub=report["hub"],ttl=report["ttl"],join="branches/join.txt")
    write(site/"branches.json",encode(manifest))
    render(site/"branches",read("branches.html"),manifest,pool=True)
    tracks=[dict(task=diffraction.TASK,kind="open",page="audits/",board="audits/rs.json",
                 join="audits/join.txt",protocol="audits/RS.md",paper=diffraction.PAPER,entries=hunt["entries"]),
            dict(task=sim.TASK,kind="practice",page="audits/practice.html",board="audits/sim.json",
                 join="audits/practice.txt",protocol="audits/SIM.md",evidence="synthetic",total=len(sim.IDS))]
    tracks.append(dict(task=audit_crb["task"],kind="open",page="audits/crb.html",board="audits/crb.json",
                       join="audits/crb.txt",protocol=audit_crb["protocol"],entries=len(audit_crb["records"]),total=3,evidence=audit_crb["evidence"]))
    tracks.append(dict(task=study["task"],kind="open",page="audits/assumptions.html",
                       board="audits/assumptions.json",join=study["join"],protocol=study["protocol"],
                       total=len(study["cases"]),entries=len(study["records"]),evidence=study["evidence"]))
    tracks.append(dict(task=scan["task"],kind="open",page="audits/senf.html",
                       board="audits/senf.json",join=scan["join"],protocol=scan["protocol"],
                       total=len(scan["cases"]),entries=len(scan["records"]),evidence=scan["evidence"]))
    tracks.append(dict(task=ris.TASK,kind="reference" if ris.FROZEN else "open",page="audits/ris.html",board="audits/ris.json",
                       join=mirror["join"],protocol=mirror["protocol"],roles=mirror["roles"],
                       entries=len(mirror["records"]),evidence=mirror["evidence"]))
    tracks.append(dict(task=airy.TASK,kind="open",page="audits/airy.html",board="audits/airy.json",
                       join=shadow["join"],protocol=shadow["protocol"],roles=shadow["roles"],
                       entries=len(shadow["records"]),evidence=shadow["evidence"]))
    labs=[dict(project=p.PROJECT,page="formal/"+p.PAGE,manifest="formal/"+p.MANIFEST,
               join="formal/"+p.JOIN) for p in PROJECTS.values()]
    catalog=dict(repo=repo,problems=index,discoveries=[discovery.LINKS,discovery.SECTOR,discovery.THREE,
                 *(conjecture_route(r) for r in targets)],join="join.txt",receipts="receipts.json",accounts="accounts.json",workshop="workshop.json",roadmap="roadmap.json",
                 library=dict(page="library/",manifest="library/index.json",join="library/join.txt"),
                 research_tree=dict(page="tree/",manifest="tree/index.json",join="tree/join.txt"),
                 atlas="atlas.json",
                 desk="desk.json",subtasks="branches.json",audits=tracks,
                 signal_processing=[dict(id="C-SP-001-Error-Sensing-Collision",task=sensing.TASK,page="signal/",
                   board="signal/sp-001.json",join=sp["join"],protocol=sp["protocol"],
                   roles=sp["roles"],entries=len(sp["records"]),points=0),
                   dict(id="C-SP-002-Window-Energy-Recovery",task=win["task"],page="signal/energy.html",
                   board="signal/sp-002.json",join=win["join"],protocol=win["protocol"],
                   roles=win["roles"],entries=len(win["records"]),points=0)],
                 formalizations=labs,formalization=dict(project=formal["project"],page="formal/",
                                    manifest="formal/project.json",join="formal/join.txt"),
                 taxonomy=dict(
                     numerical=dict(
                         page="numerical/",
                         title=["数值验证","Numerical Verification"],
                         groups=[
                             dict(id="constructions",title=["1.1 构造与编码极限","1.1 Constructions & design limits"],
                                  items=["array27-v1","labs451-v1","del16-v1","del16-w68-v1","pilot64-v1"]),
                             dict(id="audits",title=["1.2 模型审查与设计损失","1.2 Model audits & design loss"],
                                  items=["airy-128-v1","senf-lobes-v1","nf-design-v2","crb-design-v2","sim-rs-v1","ris-300-v1","sim-v1"]),
                             dict(id="recovery",title=["1.3 有限观测与信号恢复","1.3 Finite-data signal recovery"],
                                  items=["window-energy-v1","error-sensing-v2"]),
                             dict(id="conjectures",title=["1.4 理论猜想与计算证书","1.4 Conjectures & computed bounds"],
                                  items=["C-CD-003-Three-Output-Sector","C-CD-002-Two-Output-Sector","C-CD-001-Robust-Focusing"])]),
                     formal=dict(
                         page="formalization/",
                         title=["形式化 · Lean 4","Formalization · Lean 4"],
                         groups=[
                             dict(id="community",title=["2.1 社区引理证明（Lean Std）","2.1 Community lemma tracks (Lean Std)"],
                                  items=["mw-v1","crb-v1","es-v1","cd-v1"]),
                             dict(id="reuse",title=["2.2 跨项目证书复用","2.2 Certificate-to-Lean reuse"],
                                  items=["L-LR-001-Certificate-Lean-Transfer"]),
                             dict(id="reference",title=["2.3 参考形式化证明（Mathlib）","2.3 Reference formalizations (Mathlib)"],
                                  items=["L-FL-004-Hilbert-Robust-Focusing","SensingTheorem.lean","Sector.lean"]),
                             dict(id="conjectures",title=["2.4 开放猜想","2.4 Open conjectures"],
                                  items=list(conjectures.TARGETS))])))
    write(site/"problems.json",encode(catalog))
    routes=roadmap.routes(catalog)
    disc_list=roadmap.discoveries(catalog)
    import workshop
    projects=[{k:r[k] for k in ("id","code","title","page","contribution","validation","protocol","scope")} for r in routes.values()]
    workshop_data=dict(editorial,projects=projects,limits=workshop.LIMITS,
                       treeNodes=research_tree.workshop_projects(),treeRules=research_tree.RULES)
    write(site/"workshop.json",encode(dict(workshop_data,repo=repo)))
    (site/"workshop").mkdir(exist_ok=True)
    access={k:accounts[k] for k in ("repo","users","devices","permissions","role_admins","invites")}
    render(site/"workshop",read("workshop.html"),
           dict(workshop_data,**access),workshop=True)
    example=roadmap.finding(scan,repo)
    roadmap.attach(site,routes,example,SITE)
    shutil.rmtree(site/"roadmap",ignore_errors=True)
    paths=[dict(id=k,name=n,question=q,goal=g,open_question=o) for k,(n,q,g,o) in roadmap.PATHS.items()]
    write(site/"roadmap.json",encode(dict(paths=paths,projects=list(routes.values()),discoveries=disc_list,
                                       research_tree=catalog["research_tree"],example=example)))
    (site/"numerical").mkdir(exist_ok=True)
    (site/"formalization").mkdir(exist_ok=True)
    counts=dict(PRACTICE=icon,AUDITED=str(hunt["entries"]),REVERSALS=str(len(audit_crb["records"])),
                STUDIES=str(report["assumptions"]["tracks"]),SENF=str(report["senf"]["tracks"]),
                RIS=str(report["ris"]["entries"]),AIRY=str(report["airy"]["entries"]),
                SIGNAL=str(report["signal"]["entries"]),
                PILOT_TITLE=pair(CATALOG[PILOT]["title"]),PILOT_SHORT=pair(CATALOG[PILOT]["short"]))
    formal_groups=catalog["taxonomy"]["formal"]["groups"]
    formal_counts=dict(OPEN_TARGETS=target_cards(targets),OPEN_COUNT=str(len(conjectures.TARGETS)),
                       FORMAL_COUNT=str(sum(len(group["items"]) for group in formal_groups)),
                       ES_PROOFS=str(len(es_lab["contributions"])),ES_TOTAL=str(len(es_lab["tasks"])),
                       ED_PROOFS=str(len(cd_lab["contributions"])),ED_TOTAL=str(len(cd_lab["tasks"])),
                       CR_PROOFS=str(len(cr_lab["contributions"])),CR_TOTAL=str(len(cr_lab["tasks"])),
                       FORMAL=str(len(formal["contributions"])),GOALS=str(len(formal["tasks"])))
    render(site/"numerical",fill(read("numerical.html"),CARDS="".join(num_cards),**counts),
           dict(repo=repo),numerical=True)
    render(site/"formalization",fill(read("formalization.html"),**formal_counts),
           dict(repo=repo),formal_hub=True)
    atlas_cfg = roadmap.load_atlas_config()
    home_atlas = roadmap.home_map(routes,receipts or {},targets,atlas_cfg)
    write(site/"atlas.json",encode(roadmap.atlas_document(home_atlas,atlas_cfg)))
    home = fill(read("home.html"), WAVE=art.wave())
    render(site,home,dict(repo=repo,atlas=home_atlas,
                          atlasMeta=dict(canvas=atlas_cfg["canvas"],core=atlas_cfg["core"],layout=atlas_cfg["layout"]),
                          ranking=report["ranking"],
                          problems=[dict(task=p["task"],title=p["title"]) for p in report["problems"]],
                          snapshot=report["snapshot"]))

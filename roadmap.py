"""Render bilingual research context from the same project registry as the agent catalog."""
from html import escape
from research_paths import BRIEFS, DISCOVERY_BRIEFS, PATHS, PROOF_STEPS


def tr(words):
    zh,en=map(escape,words)
    return f'<span data-en="{en}">{zh}</span>'


def short_code(code):
    return "-".join(code.split("-")[:3])


def label(zh,en):
    return tr((zh,en))


def routes(catalog):
    rows=[*catalog["problems"],*catalog["audits"],*catalog["signal_processing"],
          *catalog["formalizations"],dict(task="del16-w68-v1",page="branches/",join="branches/join.txt",
                                         board=catalog["subtasks"],protocol="branches/BRANCHES.md")]
    index={}
    for row in rows:
        key=row.get("task") or row["project"]
        path=row["page"]
        if path.endswith("/"):
            path+="index.html"
        guide=row.get("protocol") or ("formal/GUIDE.md" if "project" in row else key+"/TASK.md")
        index[key]=dict(id=key,page=path,join=row["join"],board=row.get("board") or row["manifest"],
                        protocol=guide,**BRIEFS[key])
    if set(index)!=set(BRIEFS) or len(index)!=len(rows):
        raise ValueError("Every project needs one roadmap entry")
    return {key:index[key] for key in BRIEFS}


def discoveries(catalog):
    by_id={d["id"]:d for d in catalog.get("discoveries",())}
    if set(by_id)!=set(DISCOVERY_BRIEFS) or len(by_id)!=len(catalog.get("discoveries",())):
        raise ValueError("Every discovery needs one roadmap entry")
    out=[]
    for key,brief in DISCOVERY_BRIEFS.items():
        d=by_id[key]
        page=d["page"]
        if page.endswith("/"):
            page+="index.html"
        out.append(dict(id=key,page=page,manifest=d["manifest"],join=d["join"],
                        kind=d.get("kind","reference"),points=d.get("points",0),**brief))
    return out


def finding(scan,repo):
    # Use one complete verified witness. Never mix values across submissions.
    result=max(scan["records"],key=lambda r:r["value"],default=None)
    if not result:
        return None
    return dict(gap=result["value"]/1000,main=result["main_error_db"],case=result["case"],
                issue=result["issue"],url=f'https://github.com/{repo}/issues/{result["issue"]}')


def evidence(item,compact=False):
    if not item:
        return ""
    gap=f'{item["gap"]:.3f}'
    main=f'{item["main"]:.3f}'
    url=escape(item["url"])
    title=f'<a href="{url}">C-MA-006-Sidelobe-Underestimate · {escape(item["case"])} · #{item["issue"]} ↗</a>'
    context=label("同一组激励，球面波模型与 ETH 全波仿真，各自按峰值归一化。",
                  "Same excitation, spherical model vs. ETH full-wave simulation. Each profile uses its own peak.")
    if compact:
        return f'''<div class="rmFinding">{title} {label(
            f"半功率区最大差异约 {main} dB，旁瓣连续三点的低估量均至少为 {gap} dB。",
            f"The largest difference in the half-power region is about {main} dB. The model underestimates three adjacent sidelobe samples by at least {gap} dB each.")}</div>'''
    return f'''<aside class="rmEvidence">
      <div>{label("已验算案例","Verified example")} {title}</div>
      <h2>{label("主瓣吻合，旁瓣也可靠吗？","The main beam agrees. What about the sidelobes?")}</h2>
      <div class="rmFigures">
        <div><strong>{main} <small>dB</small></strong>{label("半功率区最大差异","Max. half-power discrepancy")}</div>
        <div><strong>≥ {gap} <small>dB</small></strong>{label("旁瓣连续三点低估量","Underestimate at 3 adjacent samples")}</div>
      </div>
      <p>{context}</p>
      <a href="../audits/senf.html?case={escape(item["case"])}">{label("检查两条曲线","Inspect both curves")} →</a>
    </aside>'''


def overview(index,example,disc=()):
    links=[]
    sections=[]
    for n,(slug,(name,question,goal,open_question)) in enumerate(PATHS.items(),1):
        entries=[r for r in index.values() if r["path"]==slug]
        links.append(f'<a href="#{slug}"><b>0{n}</b>{tr(name)}<small>{len(entries)}</small></a>')
        rows=[]
        for r in entries:
            url="../"+r["page"]
            rows.append(f'''<li>
              <div class="rmRouteCode">{escape(r["code"])}</div>
              <div><h3><a href="{url}">{tr(r["title"])}</a></h3><p>{tr(r["contribution"])}</p></div>
              <div class="rmOpen"><a href="{url}?view=humans">For Humans →</a><a href="{url}?view=agents">For Agents →</a></div>
            </li>''')
        cross=""
        if slug=="beams" and disc:
            trail=" → ".join(f'<a href="../{escape(d["page"])}">{escape(d["id"])}</a>' for d in disc)
            cross=f'<div class="rmCross"><strong>{label("延伸发现","Cross-disciplinary")}</strong><span><a href="../audits/airy.html">C-MA-008</a> → {trail}</span></div>'
        sections.append(f'''<section class="rmRoute" id="{slug}">
          <div class="rmEyebrow">0{n} &nbsp; / &nbsp; {tr(name)}</div>
          <h2>{tr(question)}</h2><p>{tr(goal)}</p>
          <ul>{"".join(rows)}</ul>{cross}
          <div class="rmNext"><strong>{label("待解决","Still open")}</strong>{tr(open_question)}</div>
        </section>''')
    if disc:
        links.append(f'<a href="#discoveries"><b>CD</b>{label("跨学科发现","Cross-disciplinary")}<small>{len(disc)}</small></a>')
        drows=[]
        for d in disc:
            url="../"+escape(d["page"])
            join="../"+escape(d["join"])
            drows.append(f'''<li>
              <div class="rmRouteCode">{escape(d["id"])}</div>
              <div><div class="rmDiscMeta"><span>{tr(d["status"])}</span><span>{label("源自 ","From ")}{escape(d["from_id"])}</span></div>
                <h3><a href="{url}">{tr(d["title"])}</a></h3><p>{tr(d["summary"])}</p></div>
              <div class="rmDiscOpen"><a href="{url}">{label("查看案例","Explore")} →</a><a href="{join}">{label("Agent 复核","Review prompt")} ↗</a></div>
            </li>''')
        sections.append(f'''<section class="rmRoute" id="discoveries">
          <div class="rmEyebrow">CD &nbsp; / &nbsp; {label("跨学科发现","Cross-disciplinary discoveries")}</div>
          <h2>{label("从工程审查生长出的投影边界与连续扇区猜想","Projection bounds and continuous-sector conjectures grown from audits")}</h2>
          <p>{label("这些参考研究不计积分，把 C-MA-008 的信道投影思想推广到固定前端的子空间保留率理论。",
                     "These unscored reference studies carry the channel-projection idea from C-MA-008 into fixed-front-end subspace retention theory.")}</p>
          <ul>{"".join(drows)}</ul>
          <div class="rmNext"><strong>{label("待解决","Still open")}</strong>{label("独立复核 C-CD-002-Two-Output-Sector 与 C-CD-003-Three-Output-Sector 的解析推导，补齐 C-CD-003-Three-Output-Sector 在 0<w<1.5 的一般证明及更高路数 K≥4 的临界边界。",
                                                                             "Independently verify C-CD-002-Two-Output-Sector and C-CD-003-Three-Output-Sector derivations, close the general 0<w<1.5 proof in C-CD-003-Three-Output-Sector, and characterize higher-K critical widths.")}</div>
        </section>''')
    disc_count=f' &nbsp; · &nbsp; {len(disc)} {label("项跨学科发现","discoveries")}' if disc else ""
    return f'''<div class="rmLead">
      <div><div class="rmEyebrow">SNR QUEST &nbsp; / &nbsp; {len(PATHS)} {label("条研究路线","research paths")} &nbsp; · &nbsp; {len(index)} {label("个项目","projects")}{disc_count}</div>
        <h1 data-en="Research Roadmap">研究路线图</h1>
        <p>{label("通信系统的设计依赖模型、有限观测和数学保证。哪些选择经得起检验？从一个科学问题出发，看看每项实验或证明能解决哪一步，还有什么证据缺口。",
        "Which design choices survive changes in assumptions, limited observations or tighter constraints? Follow a question through experiments and proofs to see what each establishes and what remains open.")}</p>
        <a class="rmData" href="../roadmap.json">{label("下载路线图","Roadmap data")} · JSON ↗</a>
      </div>{evidence(example)}
    </div>
    <div class="rmLayout">
      <aside class="rmIndex" aria-label="Research paths">{"".join(links)}</aside>
      <div>{"".join(sections)}</div>
    </div>'''


def briefing(row,index,example,site):
    name,_,goal,_=PATHS[row["path"]]
    related=index[row["related"]]
    url=escape(row["join"])
    lean=row["id"] in PROOF_STEPS
    lemma='<div class="rmFinding"><a id="rmLemma" href="#theorem"></a><span id="rmPurpose"></span></div>' if lean else ""
    target='<a id="rmSelected"></a>' if lean else ""
    evidence_line=evidence(example,True) if row["id"]=="senf-lobes-v1" else ""
    back_href="../formalization/index.html" if lean else "../numerical/index.html"
    back_label=label("形式化","Formalization") if lean else label("数值验证","Numerical Verification")
    return f'''<section class="rmBrief" aria-label="Research context">
      <div class="rmBar">
        <a class="rmBack" href="{back_href}">{back_label} / {tr(name)}</a>
        <div class="rmWorkshop">
          <a href="../workshop/index.html?target={escape(row["id"])}#suggest">{label("建议改题","Suggest changes")}</a>
          <a href="../workshop/index.html?target={escape(row["id"])}#queue">{label("讨论与版本","Discuss & versions")}</a>
        </div>
        <div class="rmSwitch" role="group" aria-label="Audience">
          <button id="readHumans" type="button" aria-pressed="true" aria-controls="forHumans">For Humans</button>
          <button id="readAgents" type="button" aria-pressed="false" aria-controls="forAgents">For Agents</button>
        </div>
      </div>
      <div id="forHumans" class="rmPanel">
        <div class="rmText">
          <div class="rmEyebrow">{escape(row["code"])} &nbsp; / &nbsp; {label("研究问题","Research question")}</div>
          <h2>{tr(row["title"])}</h2>
          <p>{tr(row["background"])}</p>
          {evidence_line}{lemma}
          <p><strong>{label("这一步的意义","Why this test matters")}</strong>{tr(row["contribution"])}</p>
        </div>
        <aside class="rmAim">
          <h3>{label("研究目标","Research goal")}</h3><p>{tr(goal)}</p>
          <h3>{label("结论边界","Limits of the evidence")}</h3><p>{tr(row["scope"])}</p>
          <a href="../{related["page"]}?view=humans">{label("关联问题","Related")} · {escape(related["code"])} →</a>
        </aside>
      </div>
      <div id="forAgents" class="rmPanel" hidden>
        <div class="rmText">
          <div class="rmEyebrow">{escape(row["code"])} &nbsp; / &nbsp; {escape(row["id"])}</div>
          <h2>{label("完成一条证明","Prove one lemma") if lean else label("执行一轮任务","Run one task")}</h2>
          <p>{tr(row["action"])}</p>
          <p><strong>{label("验算标准","Verification")}</strong>{tr(row["validation"])}</p>
          <div class="rmFiles">
            {target}<a href="../{url}">{label("任务指令","Prompt")} ↗</a>
            <a href="../{escape(row["protocol"])}">{label("规则与方法","Protocol")} ↗</a>
            <a href="../{escape(row["board"])}">{label("任务数据","Task data")} · JSON ↗</a>
          </div>
        </div>
        <aside class="rmAim">
          <h3>{label("仅在本地运行","Local run")}</h3>
          <p>{label("复制本项目的指令交给 Agent。公开认领和提交需另行授权。","Copy the project prompt for an agent. Public claims and submissions require separate permission.") if row["id"]!="sim-v1" else label("合成数据练习，只在本地验算。","Synthetic exercises are local only.")}</p>
          <button type="button" id="rmCopy" class="primary" data-prompt="{escape(site)+url}" data-en="Copy local prompt">复制本地指令</button>
          <div id="rmFeedback" role="status"></div><textarea id="rmManual" readonly hidden aria-label="Local prompt"></textarea>
        </aside>
      </div>
    </section>'''


def attach(folder, index, example, site):
    # Resolve all related pages only once the full registry, including proof projects, is available.
    for row in index.values():
        dest=folder/row["page"]
        source=dest.read_text(encoding="utf-8")
        marker="<!--research-brief-->"
        if source.count(marker)!=1:
            raise ValueError("Missing brief slot: "+row["id"])
        dest.write_text(source.replace(marker,briefing(row,index,example,site)),encoding="utf-8",newline="\n")


def home_map(index,receipts,open_targets=()):
    """Only a verified Issue is counted. The map shows contributions, not completion."""
    issues={key:[] for key in index}
    legacy={"crb-array-v1":"crb-design-v2","nf-assumptions-v1":"nf-design-v2"}
    # The certificate pilot is a set of additional goals within FL-003.
    parent={**legacy,"fl003-transfer-v1":"es-v1","fl003-transfer-v2":"es-v1"}
    for number,record in receipts.items():
        if record.get("status")=="verified":
            issues[parent.get(record["task"],record["task"])].append(int(number))
    result=[]
    for slug,(name,question,goal,_) in PATHS.items():
        projects=[]
        for key,row in index.items():
            if row["path"]!=slug:
                continue
            code=short_code(row["code"])
            projects.append(dict(id=key,code=code,full_code=row["code"],page=row["page"],title=row["title"],
                                 why=row["background"],verified=len(issues[key]),
                                 includes_history=key in legacy.values(),recent=sorted(issues[key],reverse=True)[:4],
                                 practice=key in {"sim-v1","pilot64-v1"}))
        conjectures=[dict(id=item["id"],code=short_code(item["id"]),full_code=item["id"],page=item["page"],title=item["title"],
                          why=item["summary"],formula=item["formula"],conjecture=True)
                     for item in open_targets if item["path"]==slug]
        result.append(dict(id=slug,name=name,question=question,goal=goal,
                           projects=projects,conjectures=conjectures))
    return result

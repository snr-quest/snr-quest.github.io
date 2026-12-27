"use strict";
const rtRows=DATA.nodes,rtRoots=Object.keys(DATA.roots),rtTargets=DATA.proof_targets||{};
const rtStatus={
 proposed:["提案 · 未送审","Proposed · Not reviewed"],unsplit:["未拆分","Unsplit"],draft:["草稿","Draft"],
 review:["待评审","In review"],changes:["需要修改","Changes requested"],ready:["待归档","Awaiting publication"],
 published:["已归档方案","Published design"],stale:["旧版 · 待复核","Prior version · Recheck"]
};
const rtShort={"CD-004":["射频链预算","RF chain budget"],"CD-005":["采样相变","Sampling transition"]};
const rtRead=()=>new URLSearchParams(location.search).get("node");
const rtValid=id=>Object.hasOwn(rtRows,id);
const rtForbidden=new Set(DATA.proof_limits?.forbidden||[]);
let rtCurrent=rtValid(rtRead())?rtRead():rtRoots[0];
let rtSelectedTarget=rtCurrent;

if($("rtDismiss"))$("rtDismiss").onclick=()=>$("rtDialog").close();

function rtLink(href,label,cls=""){
  const a=node("a",cls,label);
  a.href=href;
  if(!href.startsWith("#")&&a.origin===location.origin&&a.pathname.endsWith(".html")){
    const u=new URL(a.href);u.searchParams.set("lang",en?"en":"zh");a.href=u.href;
  }
  return a;
}
function rtNodeLink(key,label,cls="",focus=true){
  const a=rtLink("?node="+key,label,cls);
  a.dataset.key=key;
  if(key===rtCurrent)a.setAttribute("aria-current","true");
  a.onclick=e=>{
    if(e.metaKey||e.ctrlKey||e.altKey||e.shiftKey||e.button)return;
    e.preventDefault();
    rtCurrent=key;
    rtSelectedTarget=key;
    const u=new URL(location.href);u.searchParams.set("node",key);u.hash="";
    history.pushState(null,"",u);
    render();
    const el=focus?$("rtFocus"):$("rtCases").querySelector('[aria-current="true"]');
    el.focus({preventScroll:true});
    const pos=el.getBoundingClientRect();
    if(pos.top<0||pos.top>innerHeight*.6)el.scrollIntoView({block:"start"});
  };
  return a;
}
function rtGraph(key,path){
  const r=rtRows[key],solved=r.status==="verified",li=node("li",path.includes(key)?"rtPath":"");
  const a=rtNodeLink(key,null,"rtPoint"+(solved?" rtSolved":""));
  a.append(node("small","",key),node("span","",t(...r.title)));
  if(solved)a.append(node("b","rtDone","✓ "+r.points));
  else if(r.children.length)a.append(node("b","",r.points+" · "+r.children.length));
  else a.append(node("b","",String(r.points)));
  li.append(a);
  if(r.children.length){
    const sub=node("ul");
    for(const c of r.children)sub.append(rtGraph(c,path));
    li.append(sub);
  }
  return li;
}
function rtBlock(title,text,cls=""){
  const box=node("section","rtBlock "+cls);
  box.append(node("h3","",title),node("p","",text));
  return box;
}
function rtCleanProof(raw){
  const limits=DATA.proof_limits||{max_bytes:32768,max_lines:600,max_line_len:400};
  if(typeof raw!=="string")throw Error(t("请粘贴策略证明正文。","Paste a tactic proof body."));
  if(new TextEncoder().encode(raw).length>limits.max_bytes)
    throw Error(t("证明内容超出 "+limits.max_bytes+" 字节上限。","Proof exceeds "+limits.max_bytes+" bytes."));
  const proof=raw.replace(/\r\n/g,"\n").replace(/^\n+|\n+$/g,"").replace(/[ \n]+$/,"");
  const lines=proof.split("\n");
  if(!proof||lines[0].startsWith(" ")||lines.length>limits.max_lines)
    throw Error(t("须从第 1 列开始，且不超过 "+limits.max_lines+" 行。","Start at column 1 and use at most "+limits.max_lines+" lines."));
  if(/[\x00-\x09\x0b-\x1f\x7f]/.test(proof))
    throw Error(t("证明中不能包含控制字符。","Control characters are not permitted."));
  if(/["]|--|\/-|-\//.test(proof))
    throw Error(t("请删除注释和字符串字面量，仅保留 Lean 策略正文。","Remove comments and string literals; keep only tactics."));
  for(let i=0;i<lines.length;i++){
    if(lines[i].length>limits.max_line_len)
      throw Error(t("第 "+(i+1)+" 行超过 "+limits.max_line_len+" 字符。","Line "+(i+1)+" exceeds "+limits.max_line_len+" characters."));
    const tokens=lines[i].match(/#?[A-Za-z_][A-Za-z0-9_']*/g)||[];
    for(const tok of tokens){
      if(tok.startsWith("#")||rtForbidden.has(tok))
        throw Error(t("第 "+(i+1)+" 行包含禁用关键字或指令：","Line "+(i+1)+" contains forbidden token: ")+tok);
    }
  }
  return proof;
}
async function rtOpenSubmission(target,rawProof,agentRaw,feedbackEl){
  try{
    const cleaned=rtCleanProof(rawProof);
    const agentText=agentRaw.trim();
    if(agentText&&!/^[1-9][0-9]{0,14}$/.test(agentText))
      throw Error(t("Agent 编号须为正整数 Issue 号（留空则按本人提交）。","Agent ID must be a positive Issue number (or leave blank)."));
    const body=JSON.stringify({basis:target.basis,id:target.id,project:DATA.proof_limits.project,proof:cleaned});
    const digest=(await checksum(body)).slice(0,20);
    let title=DATA.proof_limits.prefix+DATA.proof_limits.project+" | "+target.id+" | "+digest;
    if(agentText)title="SNR Agent #"+agentText+" | "+title;
    const {url,manual}=newIssue(DATA.repo, {title,body});
    $("rtDialogTitle").textContent=title;
    $("rtDialogNote").textContent=t(
      "公开记录，请勿填写隐私信息。确认前建议先运行 python -I tree_proofs.py check "+target.id+" proof.txt 验证通过。原样创建 Issue 后等待 Actions 沙箱自动验算（含 Mathlib 约 1–3 分钟）。",
      "Public record. Verify locally first with `python -I tree_proofs.py check "+target.id+" proof.txt`. Submit unchanged and wait for Actions Mathlib sandbox verification."
    );
    const box=node("textarea");box.readOnly=true;box.rows=8;box.value=body;box.onclick=()=>box.select();
    const content=$("rtDialogContent");
    content.replaceChildren();
    if(manual)content.append(node("p","",t("正文较长，请复制下方 JSON 全文粘贴到 GitHub Issue 正文：","Payload is long; copy the full JSON below into the GitHub Issue body:")));
    content.append(box);
    $("rtContinue").href=url;
    $("rtDialog").showModal();
    feedbackEl.textContent="";
  }catch(err){
    feedbackEl.textContent=err.message||String(err);
    feedbackEl.className="rtMsg bad";
  }
}
function rtSubmissionBox(r){
  const targetIds=[r.id];
  if(r.split?.join_id&&rtTargets[r.split.join_id])targetIds.push(r.split.join_id);
  if(r.id==="CD-005"&&rtTargets["CD-005-JOINT"])targetIds.push("CD-005-JOINT");
  if(!targetIds.includes(rtSelectedTarget))rtSelectedTarget=targetIds[0];
  const box=node("section","rtSubmit");
  const head=node("div","rtLine");
  head.append(node("h3","",t("提交 Lean 证明 · Mathlib 4.36.0","Submit Lean Proof · Mathlib 4.36.0")),
    node("span","mono rtPts",t("首次通过获对应原创分","First verified proof earns Original points")));
  box.append(head);

  if(r.id.startsWith("CD-005-")&&rtTargets[r.id]?.existential){
    box.append(node("p","rtCallout",t(
      "分支独立证明与共享见证说明：本节点的目标自动包含存在量词 ∃ t : RT5.Candidate, RT5.valid t ∧ …，允许在分支内独立选取见证 θ。整棵树的共享见证闭环目标为 CD-005 下的 CD-005-JOINT（RT5.Joint · 400 分）。",
      "Branch vs shared witness: this branch goal proves ∃ t : RT5.Candidate, RT5.valid t ∧ … on its own candidate θ. Shared-witness closure across all branches is tracked under CD-005-JOINT (RT5.Joint · 400 pts)."
    )));
  }

  const pickLabel=node("label","rtPick");
  pickLabel.append(node("span","",t("选择要提交的证明目标","Select proof target")));
  const sel=node("select");
  for(const tid of targetIds){
    const pt=rtTargets[tid];
    const doneTag=pt.proof?t(" ✓ 已通过"," ✓ Verified"):t(" · 开放"," · Open");
    sel.add(new Option(tid+" · "+pt.decl+" · "+pt.points+t(" 分"," pts")+doneTag,tid));
  }
  sel.value=rtSelectedTarget;
  pickLabel.append(sel);
  box.append(pickLabel);

  const detail=node("div","rtTargetBody");
  box.append(detail);

  function drawTarget(){
    const pt=rtTargets[sel.value];
    detail.replaceChildren();
    const meta=node("div","rtFlags");
    meta.append(
      node("span",pt.proof?"rtChecked":"rtOpen",pt.proof?t("已验收 · @"+pt.proof.user,"Verified · @"+pt.proof.user):t("待证明 · 开放提交","Open · Accepting proofs")),
      node("span","rtPts",t("首解 "+pt.points+" 分","Original "+pt.points+" pts")),
      node("span","",pt.kind==="join"?t("组合条件","Assembly join"):pt.kind==="joint"?t("共享见证联合命题","Shared witness"):t("研究树节点","Tree obligation"))
    );
    detail.append(meta);
    const goalPre=node("pre","rtGoalCode",pt.goal);goalPre.tabIndex=0;
    detail.append(goalPre);

    const links=node("div","rtActions");
    links.append(rtLink("../"+pt.starter,t("下载起手文件 "+pt.id+".lean ↗","Starter "+pt.id+".lean ↗"),"btn"));
    if(pt.proof){
      links.append(
        rtLink("../"+pt.proof.proof,t("查看已验收证明 ↗","Verified proof ↗"),"btn primary"),
        rtLink(repoURL+"/issues/"+pt.proof.issue,"Issue #"+pt.proof.issue+" ↗")
      );
      detail.append(links);
      detail.append(node("p","rtHint",t("已完成首解（公理仅限 ","First proof verified (axioms: ")+(pt.proof.axioms.length?pt.proof.axioms.join(", "):"none")+t("）。",").")));
      return;
    }

    const cliCmd="python -I tree_proofs.py check "+pt.id+" proof.txt --submit";
    const copyCli=node("button","btn",t("复制 CLI 命令","Copy CLI command"));copyCli.type="button";
    const copyAgent=node("button","btn",t("复制 Agent 指令","Copy Agent prompt"));copyAgent.type="button";
    const msg=node("div","rtMsg");msg.setAttribute("role","status");
    copyCli.onclick=async()=>{
      try{await navigator.clipboard.writeText(cliCmd);msg.textContent=t("已复制："+cliCmd,"Copied: "+cliCmd);msg.className="rtMsg"}
      catch{msg.textContent=cliCmd;msg.className="rtMsg"}
    };
    copyAgent.onclick=async()=>{
      const briefUrl=new URL("../"+r.brief,location.href).href;
      const starterUrl=new URL("../"+pt.starter,location.href).href;
      const promptText=t(
        "请阅读 "+briefUrl+" 与起手文件 "+starterUrl+"，完成 "+pt.id+"（"+pt.decl+"）的 Lean 4.36.0 + Mathlib 证明。先运行 bash formal/mathlib_env.sh 准备环境，将 by 之后的策略正文写入 proof.txt，运行 python -I tree_proofs.py check "+pt.id+" proof.txt 验证通过后再用 --submit 公开提交并等待回执。",
        "Read "+briefUrl+" and starter "+starterUrl+" to prove "+pt.id+" ("+pt.decl+") in Lean 4.36.0 + Mathlib. Prepare env via `bash formal/mathlib_env.sh`, write only the tactics after `:= by` to proof.txt, verify locally with `python -I tree_proofs.py check "+pt.id+" proof.txt`, then submit with `--submit`."
      );
      try{await navigator.clipboard.writeText(promptText);msg.textContent=t("已复制 "+pt.id+" 的 Agent 证明指令。","Copied Agent prompt for "+pt.id+".");msg.className="rtMsg"}
      catch{msg.textContent=promptText;msg.className="rtMsg"}
    };
    links.append(copyCli,copyAgent);
    detail.append(links);
    detail.append(node("p","rtHint",t(
      "粘贴仅包含 by 之后策略的 proof 正文（不含 theorem 头部、注释、strings 或 sorry/axiom），本地建议先跑： "+cliCmd.replace(" --submit",""),
      "Paste only the Lean tactics after `:= by` (no theorem header, comments, strings, or sorry/axiom). Test locally first with: "+cliCmd.replace(" --submit","")
    )));

    const form=node("form","rtSubmitForm");
    const area=node("textarea");
    area.rows=8;area.required=true;area.maxLength=DATA.proof_limits?.max_bytes||32768;
    area.placeholder=t("例如：\nintro ...\nlinarith","Example:\nintro ...\nlinarith");
    const agentWrap=node("label","rtAgentRow");
    agentWrap.append(node("span","",t("Agent Issue 编号（可选）","Agent Issue # (optional)")));
    const agentInput=node("input");agentInput.inputMode="numeric";agentInput.maxLength=15;agentInput.placeholder="12";
    agentWrap.append(agentInput);
    const submitBtn=node("button","btn primary",t("预览证明提交 ↗","Preview proof submission ↗"));
    submitBtn.type="submit";
    form.append(area,agentWrap,submitBtn,msg);
    form.onsubmit=e=>{
      e.preventDefault();
      rtOpenSubmission(pt,area.value,agentInput.value,msg);
    };
    detail.append(form);
  }
  sel.onchange=()=>{rtSelectedTarget=sel.value;drawTarget()};
  drawTarget();
  return box;
}
function rtFocus(r){
  const pane=$("rtFocus"),root=DATA.roots[r.root],status=r.review,solved=r.status==="verified";
  const trail=node("div","rtTrail");
  for(const id of r.path){
    if(trail.children.length)trail.append(" / ");
    trail.append(id===r.id?node("b","",id):rtNodeLink(id,id));
  }
  const meta=node("div","rtFlags");
  meta.append(
    node("span","",t("第 "+r.level+" 层","Level "+r.level)),
    node("span",solved?"rtChecked":"rtOpen",solved?t("证明已验收 · @"+r.proof.user,"Proof verified · @"+r.proof.user):t("开放 · 可提交证明","Open · Proof submissions")),
    node("span","rtPts",t("首解 "+r.points+" 分","Original "+r.points+" pts")),
    node("span","rtReview",t(...rtStatus[status.status]))
  );
  pane.replaceChildren(trail,node("h2","",t(...r.title)),meta,node("p","rtClaim",t(...r.claim)));
  const ctx=node("details","rtContext");ctx.open=!r.parent;
  ctx.append(node("summary","",t("沿用的原题条件与记号","Original conditions & notation")),node("p","",t(...root.context)),
    rtLink("../"+root.original,t("完整原题 →","Original conjecture →")));
  pane.append(ctx,rtBlock(r.split?t("为什么这样拆？","Why this split?"):t("比父题少了什么？","What gets easier?"),t(...r.reduction)));
  if(r.split){
    const joins=rtBlock(t("还需证明的组合条件","Open assembly obligation")+" · "+r.split.join_id+" ("+r.split.join_points+t(" 分"," pts")+")",t(...r.split.assembly),"rtJoin");
    const parts=node("div","rtActions");
    for(const child of r.children)parts.append(rtNodeLink(child,child));
    parts.append(node("code","","→ "+r.split.join+(r.split.proof?t(" ✓"," ✓"):"")));
    joins.append(parts);
    pane.append(joins,rtBlock(t("最难的一支降难了吗？","Does the hardest branch get easier?"),t(...r.split.hardest)));
  }
  pane.append(rtBlock(t("需要警惕","Watch for"),t(...r.risk),"rtRisk"));
  if(r.prerequisites.length){
    const refs=node("div","rtActions rtRefList");
    refs.append(node("strong","",t("可参考","Prerequisites")));
    for(const ref of r.prerequisites){
      const a=rtLink("#"+ref,ref);a.title=t(...DATA.prerequisites[ref].title);refs.append(a);
    }
    pane.append(refs);
  }
  pane.append(rtSubmissionBox(r));
  const actions=node("div","rtActions rtWork");
  const discussions=status.suggestions?" ("+status.suggestions+t(" 条建议"," suggestions")+")":"";
  actions.append(rtLink("../"+r.workshop+"#queue",t("工坊拆题讨论与评审","Split discussion & review")+discussions+" →","btn"),
    rtLink("../"+r.workshop+"#suggest",t("提出改题建议","Suggest a change")),rtLink("../"+r.brief,t("Agent 任务书 ↗","Agent brief ↗")));
  if(status.issue)actions.append(rtLink("../"+r.workshop+"#record-"+status.issue,
    "#"+status.issue+" · v"+status.version+" · "+status.approvals+"/"+r.votes+t(" 同意"," approvals")));
  if(status.release)actions.append(rtLink(repoURL+"/issues/"+status.release,t("已归档 #","Archived #")+status.release));
  const source=node("div","rtSource");
  source.append(rtLink("../"+(r.parent?DATA.source:root.source),r.target+" ↗"),
    node("span","",t("Lean 4.36.0 + Mathlib · 原创计分","Lean 4.36.0 + Mathlib · Scored"))," · ",
    rtLink("#rtRules",t("规则","Rules")));
  const exact=node("details","rtContext rtLean");
  const pre=node("pre","",r.declarations.join("\n\n"));pre.tabIndex=0;
  exact.append(node("summary","",t("查看 Lean 原文与组合条件","Inspect Lean statements and joins")),pre,
    rtLink("../"+root.source,root.source.split("/").at(-1)+" ↗"),"　",rtLink("../"+DATA.source,"ResearchTree.lean ↗"));
  pane.append(exact,actions,source);
}
function rtEvidence(rows){
  const list=$("rtEvidenceGrid");list.replaceChildren();
  const valid=rows.filter(r=>r.evidence);
  const uses=valid.reduce((count,r)=>count+r.evidence.uses.length,0);
  $("rtEvidenceSummary").textContent=t("已验收引理 ","Verified lemmas ")+valid.length+"/"+rows.length+
    "   ·   "+t("直接引用 ","Direct uses ")+uses;
  for(const r of rows){
    const box=node("article","rtLemma"),proof=r.evidence;
    box.id=r.id;
    const label=node("div","rtLine");
    label.append(rtLink("../"+r.page,r.id+" · "+t(...r.title)),node("small",proof?"rtChecked":"",
      proof?t("已验收","Verified"):t("待验收","Awaiting proof")));
    const links=node("div","rtActions");
    links.append(t("参考节点","Relevant nodes"));
    for(const k of r.nodes)links.append(rtNodeLink(k,k));
    box.append(label,links);
    if(proof){
      const trail=node("div","rtActions rtProof");
      trail.append(rtLink("../"+r.library,"@"+proof.user+" · #"+proof.issue+" ↗"));
      if(proof.uses.length){
        trail.append(t("直接使用","Uses"));
        for(const id of proof.uses)trail.append(rtLink("#"+id,id));
      }else trail.append(t("无直接依赖","No direct dependencies"));
      box.append(trail);
    }
    list.append(box);
  }
}
function render(){
  translate();
  const row=rtRows[rtCurrent],root=row.root;
  const cases=$("rtCases");cases.replaceChildren();
  for(const id of rtRoots){
    const tab=rtNodeLink(id,null,"rtTab",false);
    if(id===root)tab.setAttribute("aria-current","true");
    tab.append(node("span","",id),node("b","",t(...rtShort[id])));
    cases.append(tab);
  }
  const bad=rtRead()!==null&&!rtValid(rtRead());
  $("rtAlert").hidden=!bad;
  if(bad)$("rtAlert").textContent=t("找不到该节点，当前展示第一棵树。","Unknown node. Showing the first tree.");
  const nodes=Object.values(rtRows).filter(r=>r.root===root);
  const solvedCount=Object.values(rtTargets).filter(t=>t.root===root&&t.proof).length;
  const totalCount=Object.values(rtTargets).filter(t=>t.root===root).length;
  const lemmas=Object.values(DATA.prerequisites).filter(r=>r.nodes.some(n=>rtRows[n].root===root));
  const depth=Math.max(...nodes.map(r=>r.level));
  $("rtSize").textContent=t(depth+" 层 · "+(nodes.length-1)+" 道子题 · 已证 "+solvedCount+"/"+totalCount,depth+" levels · "+(nodes.length-1)+" subproblems · "+solvedCount+"/"+totalCount+" proved");
  $("rtRefLink").textContent=t("前置引理 ","Prerequisites ")+lemmas[0].id+"–"+lemmas.at(-1).id+" ↓";
  const tree=node("ul");tree.append(rtGraph(root,row.path));$("rtGraph").replaceChildren(tree);
  rtFocus(row);rtEvidence(lemmas);
  document.title=rtCurrent+" · "+t(...row.title)+" · SNR Quest";
}
window.addEventListener("popstate",()=>{
  rtCurrent=rtValid(rtRead())?rtRead():rtRoots[0];rtSelectedTarget=rtCurrent;render();
});
render();

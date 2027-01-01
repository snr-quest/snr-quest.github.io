"use strict";
const rtRows=DATA.nodes,rtRoots=Object.keys(DATA.roots),rtTargets=DATA.proof_targets||{};
const rtStatus={
 proposed:["提案 · 未送审","Proposed · Not reviewed"],unsplit:["未拆分","Unsplit"],draft:["草稿","Draft"],
 review:["待评审","In review"],changes:["需要修改","Changes requested"],ready:["待归档","Awaiting publication"],
 published:["已归档方案","Published design"],stale:["旧版 · 待复核","Prior version · Recheck"]
};
const rtShort={"CD-004":["射频链预算","RF chain budget"],"CD-005":["采样相变","Sampling transition"],
  "CD-008":["MiLAC 刚性","MiLAC rigidity"],"CD-009":["ISAC 参考比特","ISAC reference bits"],
  "CD-010":["AIR-LLM 校准","AIR-LLM calibration"]};
const rtStarts={"CD-008":["A2","C31","D32"],"CD-009":["A1","B11","B22","C13"],
  "CD-010":["B2","A11","B11","C11"]};
const rtNarrow=matchMedia("(max-width:790px)");
let rtCurrent,rtSelectedTarget,rtInvalid,rtExpanded;
function rtFromURL(){
  const params=new URLSearchParams(location.search);
  const key=params.get("node"),tid=params.get("target");
  const target=tid??key;
  const known=Object.hasOwn(rtTargets,target);
  const owner=known?rtTargets[target].node:null;
  rtInvalid=target!==null&&(!known||(tid!==null&&key!==null&&key!==owner));
  rtCurrent=rtInvalid?(Object.hasOwn(rtRows,key)?key:rtRoots[0]):(owner??rtRoots[0]);
  rtSelectedTarget=rtInvalid?rtCurrent:(target??rtCurrent);
  rtExpanded=target===null||rtInvalid;
}
rtFromURL();
function rtChoose(tid,focus="rtFocus"){
  const pt=rtTargets[tid],u=new URL(location.href);
  const same=tid===rtSelectedTarget&&!rtInvalid;
  u.searchParams.set("node",pt.node);
  if(tid!==pt.node)u.searchParams.set("target",tid);
  else u.searchParams.delete("target");
  u.hash="";
  if(u.href!==location.href)history[same?"replaceState":"pushState"](null,"",u);
  rtFromURL();
  render();
  const el=focus==="rtCases"?$("rtCases").querySelector('[aria-current]'):$(focus);
  if(!el)return;
  el.focus({preventScroll:true});
  const pos=el.getBoundingClientRect();
  if(pos.top<0||pos.top>innerHeight*.6)el.scrollIntoView({block:"start"});
}
function rtToggleChart(){
  const show=!rtNarrow.matches||rtExpanded,btn=$("rtToggle");
  btn.setAttribute("aria-expanded",String(show));
  btn.textContent=show?t("收起树","Hide tree"):t("展开树","Show tree");
  $("rtGraph").hidden=!show;
  $("rtChartLabel").textContent=show?t("拆分提案","Proposed breakdown"):t("选择目标","Select goal");
}
$("rtToggle").onclick=()=>{rtExpanded=!rtExpanded;rtToggleChart()};
rtNarrow.addEventListener("change",rtToggleChart);
function rtPicker(targets){
  const select=$("rtJump");
  select.replaceChildren();
  select.setAttribute("aria-label",t("按证明状态跳转到目标","Find a goal by proof status"));
  for(const done of [false,true]){
    const rows=targets.filter(pt=>Boolean(pt.proof)===done);
    if(!rows.length)continue;
    const group=node("optgroup");
    group.label=(done?t("已验收","Verified"):t("待证","Open"))+" ("+rows.length+")";
    for(const pt of rows){
      const title=pt.kind==="node"?t(...pt.title):pt.kind==="joint"?t("同一组参数","Shared witness"):t("组合条件","Implication");
      const tag=done?(pt.proof.issue?"#"+pt.proof.issue:t("多模块包","Package")):pt.practice?t("练习","Practice"):pt.points+t(" 分"," pts");
      group.append(new Option(pt.id+" · "+title+" · "+tag,pt.id));
    }
    select.append(group);
  }
  select.value=rtSelectedTarget;
  select.onchange=()=>rtChoose(select.value);
  rtToggleChart();
}

function rtDot(proved){
  const dot=node("i","rtDot"+(proved?" is-proved":""));
  const text=proved?t("已证明","Proved"):t("未证明","Unproved");
  dot.title=text;
  dot.setAttribute("aria-label",text);
  return dot;
}
function rtLink(href,label,cls=""){
  const a=node("a",cls,label);
  a.href=href;
  if(!href.startsWith("#")&&a.origin===location.origin&&a.pathname.endsWith(".html")){
    const u=new URL(a.href);u.searchParams.set("lang",en?"en":"zh");a.href=u.href;
  }
  return a;
}
function rtNodeLink(key,label,cls="",focus=true,targetId=key){
  const a=rtLink("../"+rtTargets[targetId].page,label,cls);
  a.dataset.key=key;
  if(rtSelectedTarget===targetId)a.setAttribute("aria-current","true");
  a.onclick=e=>{
    if(e.metaKey||e.ctrlKey||e.altKey||e.shiftKey||e.button)return;
    e.preventDefault();
    rtChoose(targetId,focus?"rtFocus":"rtCases");
  };
  return a;
}
function rtGraph(key,path){
  const r=rtRows[key],solved=r.status==="verified",current=key===rtCurrent;
  const li=node("li",path.includes(key)?"rtPath":"");
  const card=node("div","rtPoint"+(solved?" rtSolved":"")+(current?" is-current":""));
  const main=rtNodeLink(key,null,"rtPointMain");
  main.append(node("small","",key),node("span","",t(...r.title)),node("b","",r.points?String(r.points):t("练习","Practice")),rtDot(solved));
  card.append(main);
  const extras=[];
  if(r.split?.join_id&&rtTargets[r.split.join_id])extras.push(rtTargets[r.split.join_id]);
  if(key==="CD-005"&&rtTargets["CD-005-JOINT"])extras.push(rtTargets["CD-005-JOINT"]);
  if(extras.length){
    const subs=node("div","rtPointSubs");
    for(const pt of extras){
      const proved=Boolean(pt.proof);
      const pill=rtNodeLink(key,null,"rtSubPill"+(proved?" is-proved":""),true,pt.id);
      const label=pt.kind==="joint"?t("共同参数","Shared witness"):t("组合条件","Implication");
      pill.title=pt.id+" · "+pt.decl+" ("+pt.points+t(" 分"," pts")+")";
      pill.append(node("span","",label),rtDot(proved));
      subs.append(pill);
    }
    card.append(subs);
  }
  li.append(card);
  if(r.children.length){
    const sub=node("ul");
    for(const c of r.children)sub.append(rtGraph(c,path));
    if(r.parent){
      sub.id="branches-"+key;
      const toggle=node("button","rtBranchToggle");
      toggle.type="button";
      toggle.setAttribute("aria-controls",sub.id);
      const expand=visible=>{
        sub.hidden=!visible;
        toggle.setAttribute("aria-expanded",String(visible));
        toggle.textContent=(visible?"− ":"+ ")+r.children.length+t(" 个子题"," subproblems");
      };
      toggle.onclick=()=>expand(sub.hidden);
      expand(path.includes(key));
      let subs=card.querySelector(".rtPointSubs");
      if(!subs){subs=node("div","rtPointSubs");card.append(subs);}
      subs.append(toggle);
    }
    li.append(sub);
  }
  return li;
}
function rtBlock(title,text,cls=""){
  const box=node("section","rtBlock "+cls);
  box.append(node("h3","",title),node("p","",text));
  return box;
}
function rtTargetsBox(r){
  const ids=[r.id];
  if(r.split)ids.push(r.split.join_id);
  if(rtTargets[r.id+"-JOINT"])ids.push(r.id+"-JOINT");
  const pt=rtTargets[rtSelectedTarget],proved=Boolean(pt.proof);
  const box=node("section","rtTargetCard"+(proved?" is-proved":""));
  const card=node("div");
  card.id="rtTargets";
  if(ids.length>1){
    const tabs=node("div","rtTargetTabs");
    tabs.setAttribute("role","tablist");
    tabs.setAttribute("aria-label",t("本节点的证明目标","Proof goals for this node"));
    card.setAttribute("role","tabpanel");
    card.setAttribute("aria-labelledby","tab-"+pt.id);
    card.tabIndex=0;
    for(const [i,tid] of ids.entries()){
      const target=rtTargets[tid];
      const tab=node("button","rtTargetTab");tab.type="button";tab.id="tab-"+tid;
      tab.setAttribute("role","tab");
      tab.setAttribute("aria-controls",card.id);
      tab.tabIndex=tid===pt.id?0:-1;
      tab.setAttribute("aria-selected",String(tid===pt.id));
      const label=target.kind==="node"?(r.parent?t("子题","Subproblem"):t("原题","Root")):
        target.kind==="joint"?t("共同参数","Shared witness"):t("组合条件","Implication");
      tab.append(node("span","",label),rtDot(Boolean(target.proof)));
      tab.title=tid+" · "+target.decl;
      tab.onclick=()=>rtChoose(tid,tab.id);
      tab.onkeydown=e=>{
        const move={ArrowLeft:(i+ids.length-1)%ids.length,ArrowRight:(i+1)%ids.length,Home:0,End:ids.length-1};
        if(!Object.hasOwn(move,e.key))return;
        e.preventDefault();
        const next=ids[move[e.key]];
        rtChoose(next,"tab-"+next);
      };
      tabs.append(tab);
    }
    box.append(tabs);
  }
  box.append(card);
  const flags=node("div","rtFlags");
  flags.append(node("code","rtTargetId",pt.id),
    node("span",proved?"rtChecked":"rtOpen",proved?t("已验收 · @"+pt.proof.user,"Verified · @"+pt.proof.user):t("待证明","Open")),
    node("span","rtPts",pt.practice?t("练习 · 不计分","Practice · no points"):
      proved?pt.points+t(" 分"," pts"):t("首解 "+pt.points+" 分","Original "+pt.points+" pts")));
  card.append(flags,node("h3","rtQuestion",t(...pt.question)),node("p","rtScope",t(...pt.scope)));
  if(pt.existential){
    const tip=node("p","rtCallout",t(
      "本支可自行选择符合条件的 θ。要让三支同时成立，请看 ",
      "This goal may choose its own valid θ. For all three branches together see "
    ));
    tip.append(rtNodeLink("CD-005","CD-005-JOINT →","",true,"CD-005-JOINT"));
    card.append(tip);
  }
  const goal=node("pre","rtGoalCode",pt.goal);goal.tabIndex=0;
  card.append(goal);
  const actions=node("div","rtActions");
  const brief=rtLink("../"+pt.brief,t("目标任务书 ↗","Goal brief ↗"));
  const starter=rtLink("../"+pt.starter,t("Lean 起手文件 ↗","Lean starter ↗"));
  if(proved){
    const proofBtn=rtLink("../"+pt.proof.proof,t("查看已验收证明 ↗","Verified proof ↗"),"btn primary");
    if(pt.proof.issue){
      actions.append(proofBtn,rtLink(repoURL+"/issues/"+pt.proof.issue,"Issue #"+pt.proof.issue+" ↗"),brief,starter);
    }else{
      const pkgLabel=pt.proof.module_count?t("源码包 ("+pt.proof.module_count+" 模块) ↗","Proof package ("+pt.proof.module_count+" modules) ↗"):t("源码包 ↗","Proof package ↗");
      actions.append(proofBtn,rtLink(repoURL+"/tree/main/"+pt.proof.package_path,pkgLabel));
      if(pt.proof.pr)actions.append(rtLink(repoURL+"/pull/"+pt.proof.pr,"PR #"+pt.proof.pr+" ↗"));
      actions.append(brief,starter);
    }
    card.append(actions,node("p","rtHint",t("公理依赖 · ","Axioms · ")+(pt.proof.axioms.length?pt.proof.axioms.join(", "):t("无","none"))));
  }else if(!rtInvalid){
    const copyAgent=node("button","btn primary",t("复制 Agent 提示词","Copy Agent prompt"));copyAgent.type="button";
    const copyCli=node("button","btn",t("复制本地验算命令","Copy local check"));copyCli.type="button";
    const msg=node("div","rtMsg");msg.setAttribute("role","status");
    const manual=node("textarea","rtManual");manual.readOnly=true;manual.hidden=true;manual.rows=4;
    manual.setAttribute("aria-label",t("手动复制","Copy manually"));
    const copy=async(text,sent)=>{
      try{
        await navigator.clipboard.writeText(text);
        manual.hidden=true;
        msg.textContent=sent;
      }catch{
        manual.value=text;manual.hidden=false;manual.focus();manual.select();
        msg.textContent=t("内容已选中，请手动复制。","Text selected. Copy manually.");
      }
    };
    copyAgent.onclick=()=>copy(treeAgentPrompt(pt.id,brief.href,new URL("index.json",location.href).href,false),
      t("已复制 "+pt.id+" 的提示词。","Prompt copied for "+pt.id+"."));
    copyCli.onclick=()=>copy("python -I tree_proofs.py check "+pt.id+" proof.txt",
      t("已复制本地验算命令，不会公开投稿。","Local check copied. It makes no public submission."));
    actions.append(copyAgent,copyCli,starter,brief);
    card.append(actions,node("p","rtHint",pt.practice?
      t("公开提交需本人授权。练习记录证明和署名，不计原创分。","Public submission requires permission. Practice proofs are credited without points."):
      t("公开提交需本人授权。仅首个通过验算的证明计原创分。","Public submission requires permission. Only the first verified proof earns Original points.")),msg,manual);
  }else{
    card.append(rtNodeLink(r.id,t("确认目标后继续 →","Confirm this goal to continue →"),"btn"));
  }
  return box;
}
function rtFocus(r){
  const pane=$("rtFocus"),root=DATA.roots[r.root],status=r.review;
  const trail=node("div","rtTrail");
  for(const id of r.path){
    if(trail.children.length)trail.append(" / ");
    trail.append(id===r.id?node("b","",id):rtNodeLink(id,id));
  }
  const pt=rtTargets[rtSelectedTarget];
  trail.append(node("span","rtLevel",t("第 "+r.level+" 层","Level "+r.level)));
  const title=pt.kind==="node"?t(...r.title):pt.kind==="joint"?t("三支共用一组参数","One witness for all branches"):
     t("组合条件","Implication")+" · "+t(...r.title);
  pane.replaceChildren(trail,node("h2","",title),rtTargetsBox(r));
  if(rtStarts[r.id]&&pt.kind==="node"){
    const start=node("div","rtActions rtStart");
    start.append(node("strong","",t("从小题开始","Start small")));
    for(const code of rtStarts[r.id]){
      const task=rtRows[r.id+"-"+code];
      start.append(rtNodeLink(task.id,code+" · "+t(...task.title)+" →"));
    }
    pane.append(start);
  }
  const ctx=node("details","rtContext");ctx.open=!r.parent;
  ctx.append(node("summary","",t("节点命题与原题条件","Node claim & original assumptions")),node("p","rtClaim",t(...r.claim)),
    node("p","",t(...root.context)),rtLink("../"+root.original,t("完整原题 →","Original conjecture →")));
  pane.append(ctx,rtBlock(r.split?t("为什么这样拆？","Why this split?"):t("比父题少了什么？","What gets easier?"),t(...r.reduction)));
  if(r.split){
    const j=rtTargets[r.split.join_id],joint=rtTargets[r.id+"-JOINT"];
    const title=j.proof?t("组合条件已验收","Verified implication"):t("组合条件待证","Open implication");
    const joins=rtBlock(title+" · "+j.id,t(...(j.proof?j.scope:r.split.assembly)),"rtJoin");
    const parts=node("div","rtActions");
    if(joint){
      const chip=rtNodeLink(r.id,null,"rtChildChip",true,joint.id);
      chip.append(node("span","",joint.decl),rtDot(Boolean(joint.proof)));
      parts.append(chip);
    }else{
      for(const child of r.children){
        const chip=rtNodeLink(child,null,"rtChildChip");
        chip.append(node("span","",child),rtDot(Boolean(rtRows[child].proof)));
        parts.append(chip);
      }
    }
    const joinTag=rtNodeLink(r.id,null,"rtJoinTag",true,j.id);
    joinTag.append(node("code","","→ "+j.decl),rtDot(Boolean(j.proof)));
    parts.append(joinTag);
    if(j.proof){
      const jRef=j.proof.issue?rtLink(repoURL+"/issues/"+j.proof.issue,"@"+j.proof.user+" · #"+j.proof.issue+" ↗"):
        rtLink(repoURL+"/tree/main/"+j.proof.package_path,"@"+j.proof.user+" · "+j.proof.package+" ↗");
      parts.append(rtLink("../"+j.proof.proof,t("查看证明 ↗","Verified proof ↗")),jRef);
    }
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
  const actions=node("div","rtActions rtWork");
  const discussions=status.suggestions?" ("+status.suggestions+t(" 条建议"," suggestions")+")":"";
  actions.append(node("span","rtReview",t(...rtStatus[status.status])),
    rtLink("../"+r.workshop+"#queue",t("工坊拆题讨论与评审","Split discussion & review")+discussions+" →","btn"),
    rtLink("../"+r.workshop+"#suggest",t("提出改题建议","Suggest a change")));
  if(status.issue)actions.append(rtLink("../"+r.workshop+"#record-"+status.issue,
    "#"+status.issue+" · v"+status.version+" · "+status.approvals+"/"+r.votes+t(" 同意"," approvals")));
  if(status.release)actions.append(rtLink(repoURL+"/issues/"+status.release,t("已归档 #","Archived #")+status.release));
  const source=node("div","rtSource");
  const declSrc=r.parent||pt.kind!=="node"?(pt.source||root.tree_source):root.source;
  source.append(rtLink("../"+declSrc,pt.decl+" ↗"),
    node("span","","Lean 4.36.0 + Mathlib · "+(pt.practice?t("练习","Practice"):t("原创计分","Scored")))," · ",
    rtLink("#rtRules",t("规则","Rules")));
  const exact=node("details","rtContext rtLean");
  const pre=node("pre","",r.declarations.join("\n\n"));pre.tabIndex=0;
  const extraLinks=[];
  for(const esrc of (root.extra_tree_sources||[]))extraLinks.push("　",rtLink("../"+esrc,esrc.split("/").at(-1)+" ↗"));
  exact.append(node("summary","",t("查看 Lean 原文与组合条件","Inspect Lean statements and joins")),pre,
    rtLink("../"+root.source,root.source.split("/").at(-1)+" ↗"),"　",rtLink("../"+root.tree_source,root.tree_source.split("/").at(-1)+" ↗"),...extraLinks);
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
  $("rtAlert").hidden=!rtInvalid;
  if(rtInvalid)$("rtAlert").textContent=t("目标不存在或与节点不匹配。请重新选择证明目标。","Unknown goal or mismatched node. Choose a goal to continue.");
  const nodes=Object.values(rtRows).filter(r=>r.root===root);
  const targets=Object.values(rtTargets).filter(pt=>pt.root===root);
  rtPicker(targets);
  const solvedCount=targets.filter(pt=>pt.proof).length,totalCount=targets.length;
  const lemmas=Object.values(DATA.prerequisites).filter(r=>r.nodes.some(n=>rtRows[n].root===root));
  const depth=Math.max(...nodes.map(r=>r.level));
  $("rtSize").textContent=t(depth+" 层 · 已证目标 "+solvedCount+"/"+totalCount,depth+" levels · "+solvedCount+"/"+totalCount+" goals verified");
  $("rtEvidence").hidden=lemmas.length===0;
  $("rtRefLink").href=lemmas.length?"#rtEvidence":"../"+DATA.roots[root].original;
  $("rtRefLink").textContent=lemmas.length?t("前置引理 ","Prerequisites ")+lemmas[0].id+"–"+lemmas.at(-1).id+" ↓":
    t("阅读原题 →","Original question →");
  const tree=node("ul");tree.append(rtGraph(root,row.path));$("rtGraph").replaceChildren(tree);
  rtFocus(row);rtEvidence(lemmas);
  document.title=rtSelectedTarget+" · "+t(...rtTargets[rtSelectedTarget].title)+" · SNR Quest";
}
window.addEventListener("popstate",()=>{
  rtFromURL();
  render();
});
render();

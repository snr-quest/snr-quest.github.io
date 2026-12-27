"use strict";
const rtRows=DATA.nodes,rtRoots=Object.keys(DATA.roots),rtTargets=DATA.proof_targets||{};
const rtStatus={
 proposed:["提案 · 未送审","Proposed · Not reviewed"],unsplit:["未拆分","Unsplit"],draft:["草稿","Draft"],
 review:["待评审","In review"],changes:["需要修改","Changes requested"],ready:["待归档","Awaiting publication"],
 published:["已归档方案","Published design"],stale:["旧版 · 待复核","Prior version · Recheck"]
};
const rtShort={"CD-004":["射频链预算","RF chain budget"],"CD-005":["采样相变","Sampling transition"]};
const rtRead=()=>new URLSearchParams(location.search).get("node");
const rtReadTarget=()=>new URLSearchParams(location.search).get("target");
const rtValid=id=>Object.hasOwn(rtRows,id);
let rtCurrent=rtValid(rtRead())?rtRead():rtRoots[0];
let rtSelectedTarget=rtTargets[rtReadTarget()]?rtReadTarget():rtCurrent;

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
  const a=rtLink("?node="+key+(targetId!==key?"&target="+targetId:""),label,cls);
  a.dataset.key=key;
  if(targetId===key&&key===rtCurrent)a.setAttribute("aria-current","true");
  if(targetId!==key&&rtSelectedTarget===targetId)a.setAttribute("aria-current","true");
  a.onclick=e=>{
    if(e.metaKey||e.ctrlKey||e.altKey||e.shiftKey||e.button)return;
    e.preventDefault();
    rtCurrent=key;
    rtSelectedTarget=targetId;
    const u=new URL(location.href);u.searchParams.set("node",key);
    if(targetId!==key)u.searchParams.set("target",targetId);else u.searchParams.delete("target");
    u.hash="";
    history.pushState(null,"",u);
    render();
    const el=targetId!==key?($("rtTargets")||$("rtFocus")):(focus?$("rtFocus"):$("rtCases").querySelector('[aria-current="true"]'));
    if(!el)return;
    el.focus({preventScroll:true});
    const pos=el.getBoundingClientRect();
    if(pos.top<0||pos.top>innerHeight*.6)el.scrollIntoView({block:"start"});
  };
  return a;
}
function rtGraph(key,path){
  const r=rtRows[key],solved=r.status==="verified",current=key===rtCurrent;
  const li=node("li",path.includes(key)?"rtPath":"");
  const card=node("div","rtPoint"+(solved?" rtSolved":"")+(current?" is-current":""));
  const main=rtNodeLink(key,null,"rtPointMain");
  main.append(node("small","",key),node("span","",t(...r.title)),node("b","",String(r.points)),rtDot(solved));
  card.append(main);
  const extras=[];
  if(r.split?.join_id&&rtTargets[r.split.join_id])extras.push(rtTargets[r.split.join_id]);
  if(key==="CD-005"&&rtTargets["CD-005-JOINT"])extras.push(rtTargets["CD-005-JOINT"]);
  if(extras.length){
    const subs=node("div","rtPointSubs");
    for(const pt of extras){
      const proved=Boolean(pt.proof);
      const pill=rtNodeLink(key,null,"rtSubPill"+(proved?" is-proved":""),true,pt.id);
      const label=pt.kind==="joint"?t("共享见证 JOINT","Shared JOINT"):t("拼装 JOIN","Join");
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
  const targetIds=[r.id];
  if(r.split?.join_id&&rtTargets[r.split.join_id])targetIds.push(r.split.join_id);
  if(r.id==="CD-005"&&rtTargets["CD-005-JOINT"])targetIds.push("CD-005-JOINT");
  if(!targetIds.includes(rtSelectedTarget))rtSelectedTarget=targetIds[0];

  const pt=rtTargets[rtSelectedTarget],proved=Boolean(pt.proof);
  const card=node("section","rtTargetCard"+(proved?" is-proved":""));
  card.id="rtTargets";
  card.tabIndex=-1;

  if(targetIds.length>1){
    const tabs=node("div","rtTargetTabs");
    tabs.setAttribute("role","tablist");
    for(const tid of targetIds){
      const row=rtTargets[tid],done=Boolean(row.proof);
      const tab=node("button","rtTargetTab");tab.type="button";
      tab.setAttribute("role","tab");
      tab.setAttribute("aria-selected",String(tid===rtSelectedTarget));
      const label=tid===r.id?r.id:row.kind==="joint"?t("共享见证 JOINT","Shared JOINT"):t("拼装 JOIN","Join");
      tab.append(node("span","",label+" · "+row.points),rtDot(done));
      tab.onclick=()=>{
        rtSelectedTarget=tid;
        const u=new URL(location.href);u.searchParams.set("node",r.id);
        if(tid!==r.id)u.searchParams.set("target",tid);else u.searchParams.delete("target");
        history.replaceState(null,"",u);
        render();
      };
      tabs.append(tab);
    }
    card.append(tabs);
  }

  const titleRow=node("div","rtFlags");
  titleRow.append(
    rtDot(proved),
    node("code","rtTargetId",pt.id),
    node("span","",pt.decl),
    node("span","rtPts",t("首解 "+pt.points+" 分","Original "+pt.points+" pts")),
    node("span",proved?"rtChecked":"rtOpen",proved?t("已验收 · @"+pt.proof.user,"Verified · @"+pt.proof.user):t("待证明","Open"))
  );
  card.append(titleRow);

  if(pt.existential){
    card.append(node("p","rtCallout",t(
      "分支独立证明与共享见证说明：本节点目标包含独立存在量词 ∃ t : RT5.Candidate, RT5.valid t ∧ …，可在分支内单独选取见证 θ；全树共享见证闭环为 CD-005 下的 CD-005-JOINT（RT5.Joint · 400 分）。",
      "Branch vs shared witness: this branch proves ∃ t : RT5.Candidate, RT5.valid t ∧ … on its own candidate θ. Shared-witness closure is tracked at CD-005-JOINT (RT5.Joint · 400 pts)."
    )));
  }

  const goalPre=node("pre","rtGoalCode",pt.goal);goalPre.tabIndex=0;
  card.append(goalPre);

  const actions=node("div","rtActions");
  actions.append(rtLink("../"+pt.starter,t("起手文件 "+pt.id+".lean ↗","Starter "+pt.id+".lean ↗"),"btn"));
  if(proved){
    actions.append(
      rtLink("../"+pt.proof.proof,t("查看已验收证明 ↗","Verified proof ↗"),"btn primary"),
      rtLink(repoURL+"/issues/"+pt.proof.issue,"Issue #"+pt.proof.issue+" ↗")
    );
    card.append(actions,node("p","rtHint",t("公理依赖：","Axioms: ")+(pt.proof.axioms.length?pt.proof.axioms.join(", "):"none")));
  }else{
    const cliCmd="python -I tree_proofs.py check "+pt.id+" proof.txt --submit";
    const copyAgent=node("button","btn primary",t("一键复制 Agent 提示词","Copy Agent prompt"));copyAgent.type="button";
    const copyCli=node("button","btn",t("复制 CLI 命令","Copy CLI command"));copyCli.type="button";
    const msg=node("div","rtMsg");msg.setAttribute("role","status");
    copyAgent.onclick=async()=>{
      const briefUrl=new URL("../"+r.brief,location.href).href;
      const starterUrl=new URL("../"+pt.starter,location.href).href;
      const promptText=t(
        "请阅读 "+briefUrl+" 与起手文件 "+starterUrl+"，完成 "+pt.id+"（"+pt.decl+"）的 Lean 4.36.0 + Mathlib 证明。先运行 bash formal/mathlib_env.sh 准备环境，将 := by 之后的策略正文写入 proof.txt，运行 python -I tree_proofs.py check "+pt.id+" proof.txt 本地验算通过后再用 --submit 公开提交 SNR Tree Issue 并等待回执返回链接。",
        "Read "+briefUrl+" and starter "+starterUrl+" to prove "+pt.id+" ("+pt.decl+") in Lean 4.36.0 + Mathlib. Run `bash formal/mathlib_env.sh`, write only the tactics after `:= by` to proof.txt, verify locally with `python -I tree_proofs.py check "+pt.id+" proof.txt`, then submit with `--submit` and wait for the receipt."
      );
      try{await navigator.clipboard.writeText(promptText);msg.textContent=t("已复制 "+pt.id+" 的 Agent 提示词。","Copied Agent prompt for "+pt.id+".");msg.className="rtMsg"}
      catch{msg.textContent=promptText;msg.className="rtMsg"}
    };
    copyCli.onclick=async()=>{
      try{await navigator.clipboard.writeText(cliCmd);msg.textContent=t("已复制："+cliCmd,"Copied: "+cliCmd);msg.className="rtMsg"}
      catch{msg.textContent=cliCmd;msg.className="rtMsg"}
    };
    actions.append(copyAgent,copyCli);
    card.append(actions,msg);
  }
  return card;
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
    rtDot(solved),
    node("span","",t("第 "+r.level+" 层","Level "+r.level)),
    node("span",solved?"rtChecked":"rtOpen",solved?t("证明已验收 · @"+r.proof.user,"Proof verified · @"+r.proof.user):t("开放 · Agent 可提交","Open · Agent proofs")),
    node("span","rtPts",t("首解 "+r.points+" 分","Original "+r.points+" pts")),
    node("span","rtReview",t(...rtStatus[status.status]))
  );
  pane.replaceChildren(trail,node("h2","",t(...r.title)),meta,node("p","rtClaim",t(...r.claim)),rtTargetsBox(r));
  const ctx=node("details","rtContext");ctx.open=!r.parent;
  ctx.append(node("summary","",t("沿用的原题条件与记号","Original conditions & notation")),node("p","",t(...root.context)),
    rtLink("../"+root.original,t("完整原题 →","Original conjecture →")));
  pane.append(ctx,rtBlock(r.split?t("为什么这样拆？","Why this split?"):t("比父题少了什么？","What gets easier?"),t(...r.reduction)));
  if(r.split){
    const joins=rtBlock(t("还需证明的组合条件","Open assembly obligation")+" · "+r.split.join_id+" ("+r.split.join_points+t(" 分"," pts")+")",t(...r.split.assembly),"rtJoin");
    const parts=node("div","rtActions");
    for(const child of r.children){
      const chip=rtNodeLink(child,null,"rtChildChip");
      chip.append(node("span","",child),rtDot(rtRows[child]?.status==="verified"));
      parts.append(chip);
    }
    const joinTag=node("span","rtJoinTag");
    joinTag.append(node("code","","→ "+r.split.join),rtDot(Boolean(r.split.proof)));
    parts.append(joinTag);
    if(r.split.proof){
      parts.append(
        rtLink("../"+r.split.proof.proof,t("查看证明 ↗","Verified proof ↗")),
        rtLink(repoURL+"/issues/"+r.split.proof.issue,"@"+r.split.proof.user+" · #"+r.split.proof.issue+" ↗")
      );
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
  rtCurrent=rtValid(rtRead())?rtRead():rtRoots[0];
  rtSelectedTarget=rtTargets[rtReadTarget()]?rtReadTarget():rtCurrent;
  render();
});
render();

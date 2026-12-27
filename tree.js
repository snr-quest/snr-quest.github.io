"use strict";
const rtRows=DATA.nodes,rtRoots=Object.keys(DATA.roots);
const rtStatus={
 proposed:["提案 · 未送审","Proposed · Not reviewed"],unsplit:["未拆分","Unsplit"],draft:["草稿","Draft"],
 review:["待评审","In review"],changes:["需要修改","Changes requested"],ready:["待归档","Awaiting publication"],
 published:["已归档方案","Published design"],stale:["旧版 · 待复核","Prior version · Recheck"]
};
const rtShort={"CD-004":["射频链预算","RF chain budget"],"CD-005":["采样相变","Sampling transition"]};
const rtRead=()=>new URLSearchParams(location.search).get("node");
const rtValid=id=>Object.hasOwn(rtRows,id);
let rtCurrent=rtValid(rtRead())?rtRead():rtRoots[0];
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
  const r=rtRows[key],li=node("li",path.includes(key)?"rtPath":"");
  const a=rtNodeLink(key,null,"rtPoint");
  a.append(node("small","",key),node("span","",t(...r.title)));
  if(r.children.length)a.append(node("b","",String(r.children.length)));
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
function rtFocus(r){
  const pane=$("rtFocus"),root=DATA.roots[r.root],status=r.review;
  const trail=node("div","rtTrail");
  for(const id of r.path){
    if(trail.children.length)trail.append(" / ");
    trail.append(id===r.id?node("b","",id):rtNodeLink(id,id));
  }
  const meta=node("div","rtFlags");
  meta.append(node("span","",t("第 "+r.level+" 层","Level "+r.level)),
    node("span","rtOpen",t("开放 · 未证明","Open · Unproved")),node("span","rtReview",t(...rtStatus[status.status])));
  pane.replaceChildren(trail,node("h2","",t(...r.title)),meta,node("p","rtClaim",t(...r.claim)));
  const ctx=node("details","rtContext");ctx.open=!r.parent;
  ctx.append(node("summary","",t("沿用的原题条件与记号","Original conditions & notation")),node("p","",t(...root.context)),
    rtLink("../"+root.original,t("完整原题 →","Original conjecture →")));
  pane.append(ctx,rtBlock(r.split?t("为什么这样拆？","Why this split?"):t("比父题少了什么？","What gets easier?"),t(...r.reduction)));
  if(r.split){
    const joins=rtBlock(t("还需证明的组合条件","Open assembly obligation"),t(...r.split.assembly),"rtJoin");
    const parts=node("div","rtActions");
    for(const child of r.children)parts.append(rtNodeLink(child,child));
    parts.append(node("code","","→ "+r.split.join));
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
  actions.append(rtLink("../"+r.workshop+"#queue",t("工坊讨论与评审","Discussion & review")+discussions+" →","btn primary"),
    rtLink("../"+r.workshop+"#suggest",t("提出建议","Suggest a change")),rtLink("../"+r.brief,t("Agent 任务书 ↗","Agent brief ↗")));
  if(status.issue)actions.append(rtLink("../"+r.workshop+"#record-"+status.issue,
    "#"+status.issue+" · v"+status.version+" · "+status.approvals+"/"+r.votes+t(" 同意"," approvals")));
  if(status.release)actions.append(rtLink(repoURL+"/issues/"+status.release,t("已归档 #","Archived #")+status.release));
  const source=node("div","rtSource");
  source.append(rtLink("../"+(r.parent?DATA.source:root.source),r.target+" ↗"),
    node("span","",t("仅检查命题类型 · 0 分","Type checks only · 0 points"))," · ",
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
  const lemmas=Object.values(DATA.prerequisites).filter(r=>r.nodes.some(n=>rtRows[n].root===root));
  const depth=Math.max(...nodes.map(r=>r.level));
  $("rtSize").textContent=t(depth+" 层 · "+(nodes.length-1)+" 道子题",depth+" levels · "+(nodes.length-1)+" subproblems");
  $("rtRefLink").textContent=t("前置引理 ","Prerequisites ")+lemmas[0].id+"–"+lemmas.at(-1).id+" ↓";
  const tree=node("ul");tree.append(rtGraph(root,row.path));$("rtGraph").replaceChildren(tree);
  rtFocus(row);rtEvidence(lemmas);
  document.title=rtCurrent+" · "+t(...row.title)+" · SNR Quest";
}
window.addEventListener("popstate",()=>{
  rtCurrent=rtValid(rtRead())?rtRead():rtRoots[0];render();
});
render();

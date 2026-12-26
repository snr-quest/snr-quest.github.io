"use strict";
const records=[...DATA.references,...DATA.certificates];
let active=records.find(c=>c.sha256===location.hash.slice(1))||DATA.references[location.hash==="#LR02"?1:0];
function link(href,text,cls=""){
  const a=node("a",cls,text);a.href=href;return a;
}
function sourcePage(key){
  return key==="LR01"?"../signal/index.html":"../signal/energy.html";
}
function metric(key){
  return key==="LR01"?t("61 点采样 RMSE","61-sample RMSE"):t("窗内能量 ≥ 99% · 全时域 L²/√61","≥99% energy in view · whole-line L²/√61");
}
function issue(n){return repoURL+"/issues/"+n}
function pct(c){return (c.floor_ppm/10000).toFixed(4)+"%"}
function selectCert(c){
  active=c;drawFlow();
}
function slider(){
  const p=Number($("helpRate").value);
  note("rate",p.toFixed(1)+"%");
  const fails=(1000-Math.round(p*10))*active.half>1000*active.rhs;
  note("verdict",fails?t("帮助不足。至少一个输入的期望误差必定超出预算。","Too little help. At least one expected error must exceed the budget."):
    t("通过这项必要条件。能否实现恢复仍需其他证据。","This necessary condition holds. Recovery is still unproven."),fails);
}
function drawFlow(){
  const c=active,k=c.goal;
  $("channels").replaceChildren();
  for(const ref of DATA.references){
    const button=node("button","",ref.project);button.type="button";
    button.setAttribute("aria-pressed",String(ref.goal===k));
    button.onclick=()=>selectCert(ref);
    $("channels").append(button);
  }
  const flow=$("flow");flow.replaceChildren();
  function step(title,value,desc,a){
    if(flow.children.length)flow.append(node("span","libArrow","→"));
    const div=node("div","libStep");
    div.append(node("span","",title),node("strong","",value),node("small","",desc),a);flow.append(div);
  }
  step(c.project+" · "+(c.issue?"#"+c.issue:t("参考构造","Reference")),c.candidate.case,metric(k),
       link(c.issue?issue(c.issue):sourcePage(k),c.issue?"@"+c.user+" ↗":t("查看信号族 ↗","Signal family ↗")));
  step(t("数值证书 · 微单位","Certificate · micro-units"),"H = "+c.half,t("半距离下界，预算上界 U = ","Half-distance floor, budget ceiling U = ")+c.rhs,
       link(c.sha256+".json",c.sha256.slice(0,12)+"… ↗"));
  const r=DATA.results[k],solved=r?.sha256===c.sha256;
  step("FL-003 · "+(c.issue?k:t("示例","Example")),"p ≥ "+pct(c),t("必要下界 1 − U/H，向下取整","Necessary floor 1 − U/H, rounded down"),
       c.issue?(solved?link(k+".lean",t("下载已验收证明 ↗","Accepted proof ↗")):link("#"+k,t("查看目标 →","View target →"))):
       link("Example"+k+".lean",t("整数算例 · Lean ↗","Integer example · Lean ↗")));
  slider();
}
function drawTargets(){
  $("targets").replaceChildren();
  for(const [k,v] of Object.entries(DATA.goals)){
    const r=DATA.results[k],card=node("article","libTask");card.id=k;
    const ready=DATA.certificates.filter(c=>c.goal===k&&c.eligible);
    const title=k+"   /   "+v.project+" → FL-003";
    const badge=r?t("已首解","Solved"):ready.length?t("待证明","Ready for proof"):t("待数值证书","Needs certificate");
    const bar=node("div","between");bar.append(node("span","mono",title),node("span","mono",badge));
    card.append(bar,node("h3","",t("证明必须有 p > ","Prove that p must exceed ")+(100*v.num/v.den)+"%"),
      node("p","",v.case+" · "+metric(k)),node("p","",t("需要通过原题验算的社区证书，且 ","A verified community certificate must satisfy ")+(v.den-v.num)+"H > "+v.den+"U."));
    const actions=node("div","libActions");
    if(r){
      card.append(node("p","","@"+r.user+" · #"+r.issue+" ← "+v.case+" #"+r.source));
      const awards=DATA.awards.filter(a=>a.lemma===k);
      card.append(node("p","",awards.map(a=>"@"+a.user+" "+(a.tier==="reuse"?t("复用","Reuse"):t("原创","Original"))+" +"+a.points).join(" · ")));
      actions.append(link(k+".lean",t("Lean 证明 ↗","Lean proof ↗"),"btn primary"),link(issue(r.issue),"#"+r.issue+" ↗"));
    }else if(ready.length){
      card.append(node("pre","","python -I library.py "+k+" --source "+ready[0].issue));
      actions.append(link("join.txt",t("开始证明 ↗","Start proof ↗"),"btn primary"));
    }else{
      actions.append(link(sourcePage(k),t("寻找证书 →","Find certificate →"),"btn primary"));
    }
    actions.append(link("LIBRARY.md",t("验算协议","Protocol")));
    card.append(actions);$("targets").append(card);
  }
}
function drawRecords(){
  const list=$("entries"),filter=$("filter").value;list.replaceChildren();
  function row(project,title,desc,links){
    if(filter&&project!==filter)return;
    const el=node("div","libEntry"),body=node("div",""),buttons=node("div","libActions");
    body.append(node("span","mono",project+"   /   "+title),node("small","",desc));buttons.append(...links);
    el.append(body,buttons);list.append(el);
  }
  for(const c of records){
    const view=node("button","",t("复算下界","Inspect floor"));
    view.onclick=()=>{selectCert(c);history.replaceState(null,"","#"+c.sha256);$("flowTitle").scrollIntoView()};
    const who=c.issue?"@"+c.user+" · #"+c.issue:t("参考 · 不计分","Reference · unscored");
    const used=DATA.results[c.goal]?.sha256===c.sha256;
    const state=c.issue?(used?t("已复用","Reused"):c.eligible?t("可用于证明","Eligible"):t("未达门槛","Below threshold")):t("整数算例","Integer example");
    row(c.project,c.candidate.case+" · "+who,metric(c.goal)+" · "+state+" · "+c.sha256.slice(0,12)+"…",
      [view,link(c.sha256+".json","JSON ↗"),c.issue?link(issue(c.issue),"#"+c.issue+" ↗"):link("Example"+c.goal+".lean","Lean ↗")]);
  }
  for(const r of Object.values(DATA.results)){
    row("FL-003",r.id+" · @"+r.user,t("直接使用证书 #","Direct certificate #")+r.source+" · "+r.sha256.slice(0,12)+"…",
      [link(issue(r.source),"#"+r.source+" ↗"),link(issue(r.issue),"#"+r.issue+" ↗"),link(r.id+".lean","Lean ↗")]);
  }
  for(const r of DATA.lemmas)row("FL-003",r.id+" · @"+r.user,r.uses.length?t("直接使用 ","Directly uses ")+r.uses.join(", "):t("独立证明","Standalone proof"),[link("../formal/sensing.html?id="+r.id,r.id+" ↗"),link(issue(r.issue),"#"+r.issue+" ↗")]);
  if(!DATA.lemmas.length)row("FL-003",t("误差感知","Error Sensing"),t("28 条既有引理，暂无社区证明。相关链接不产生复用积分。","28 existing lemmas. No community proofs yet. Related links earn no credit."),[link("../formal/sensing.html",t("查看引理 →","Browse lemmas →"))]);
}
function render(){translate();drawFlow();drawTargets();drawRecords()}
$("helpRate").oninput=slider;$("filter").onchange=drawRecords;
render();
if(["#LR01","#LR02"].includes(location.hash))$(location.hash.slice(1)).scrollIntoView();

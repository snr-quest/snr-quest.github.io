"use strict";
const records=[...DATA.references,...DATA.certificates];
let active=records.find(c=>c.sha256===location.hash.slice(1))||DATA.references[["#LR02","#E99R"].includes(location.hash)?1:0];
function link(href,text,cls=""){
  const a=node("a",cls,text);a.href=href;return a;
}
function sourcePage(key){
  return key==="B09"?"../signal/index.html":"../signal/energy.html";
}
function metric(key){
  return key==="B09"?t("61 点采样 RMSE","61-sample RMSE"):t("窗内能量 ≥ 99% · 全时域 L²/√61","≥99% energy in view · whole-line L²/√61");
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
  const c=active,k=c.goal,lane=c.candidate.case;
  $("channels").replaceChildren();
  for(const ref of DATA.references){
    const button=node("button","",ref.project);button.type="button";
    button.setAttribute("aria-pressed",String(ref.candidate.case===lane));
    button.onclick=()=>selectCert(ref);
    $("channels").append(button);
  }
  const flow=$("flow");flow.replaceChildren();
  function step(title,value,desc,a){
    if(flow.children.length)flow.append(node("span","libArrow","→"));
    const div=node("div","libStep");
    div.append(node("span","",title),node("strong","",value),node("small","",desc),a);flow.append(div);
  }
  step(c.project+" · "+(c.issue?"#"+c.issue:t("参考构造","Reference")),c.candidate.case,metric(lane),
       link(c.issue?issue(c.issue):sourcePage(lane),c.issue?"@"+c.user+" ↗":t("查看信号族 ↗","Signal family ↗")));
  step(t("数值证书 · 微单位","Certificate · micro-units"),"H = "+c.half,t("半距离下界，预算上界 U = ","Half-distance floor, budget ceiling U = ")+c.rhs,
       link(c.sha256+".json",c.sha256.slice(0,12)+"… ↗"));
  const r=DATA.results[k],solved=r?.sha256===c.sha256;
  step("FL-003 · "+(c.issue?k:t("示例","Example")),"p ≥ "+pct(c),t("必要下界 1 − U/H，向下取整","Necessary floor 1 − U/H, rounded down"),
       c.issue?(solved?link(k+".lean",t("下载已验收证明 ↗","Accepted proof ↗")):link("#"+k,t("查看目标 →","View target →"))):
       link("Example"+lane+".lean",t("整数算例 · Lean ↗","Integer example · Lean ↗")));
  slider();
}
function drawTargets(){
  $("targets").replaceChildren();
  for(const [k,v] of Object.entries(DATA.goals)){
    const r=DATA.results[k],card=node("article","libTask");card.id=k;
    const ready=DATA.certificates.filter(c=>c.goal===k&&c.eligible);
    const badge=r?t("已首解","Solved"):ready.length?t("待证明","Ready for proof"):t("待数值证书","Needs certificate");
    const bar=node("div","between");bar.append(node("span","mono",k+"   /   FL-003"),node("span","mono",badge));
    card.append(bar,node("h3","",t("证明通用预算界","Prove the general budget bound")+"  (1 − p)H ≤ U"),
      node("p","",t("给定 a + b ≥ 2H，且两项期望误差都不超过 U。任选一条达标证书，Lean 将通用证明应用于对应数值。","Assume a + b ≥ 2H and both expected errors are at most U. Choose either eligible source. Lean specializes the same proof to its values.")));
    for(const lane of v.cases){
      const spec=DATA.lanes[lane],pool=ready.filter(c=>c.candidate.case===lane);
      const line=node("div","libLane");
      line.append(link(sourcePage(lane),spec.project+" · "+lane+" ↗"),node("span","",metric(lane)),
        node("strong","",(spec.den-spec.num)+"H > "+spec.den+"U → p > "+(100*spec.num/spec.den)+"%"),
        node("small","",pool.length+t(" 份达标证书"," eligible certificates")));
      card.append(line);
    }
    const actions=node("div","libActions");
    if(r){
      const used=ready.find(c=>c.sha256===r.sha256);
      card.append(node("p","","@"+r.user+" · #"+r.issue+" ← "+used.candidate.case+" #"+r.source));
      const awards=DATA.awards.filter(a=>a.lemma===k);
      card.append(node("p","",awards.map(a=>"@"+a.user+" "+(a.tier==="reuse"?t("复用","Reuse"):t("原创","Original"))+" +"+a.points).join(" · ")));
      actions.append(link(k+".lean",t("Lean 证明 ↗","Lean proof ↗"),"btn primary"),link(issue(r.issue),"#"+r.issue+" ↗"));
    }else{
      if(ready.length)card.append(node("pre","","python -I library.py "+k+" --source "+ready[0].issue));
      actions.append(link("join.txt",ready.length?t("开始证明 ↗","Start proof ↗"):t("寻找证书 ↗","Find a certificate ↗"),"btn primary"));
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
    row(c.project,c.candidate.case+" · "+who+(c.issue?(c.record?t(" · 刷新纪录"," · Record"):t(" · 仅入库"," · Library only")):""),metric(c.candidate.case)+" · "+state+" · "+c.sha256.slice(0,12)+"…",
      [view,link(c.sha256+".json","JSON ↗"),c.issue?link(issue(c.issue),"#"+c.issue+" ↗"):link("Example"+c.candidate.case+".lean","Lean ↗")]);
  }
  for(const r of Object.values(DATA.results)){
    row("FL-003",r.id+" · @"+r.user,t("直接使用证书 #","Direct certificate #")+r.source+" · "+r.sha256.slice(0,12)+"…",
      [link(issue(r.source),"#"+r.source+" ↗"),link(issue(r.issue),"#"+r.issue+" ↗"),link(r.id+".lean","Lean ↗")]);
  }
  for(const r of DATA.lemmas)row("FL-003",r.id+" · @"+r.user+(r.practice?t(" · 练习"," · Practice"):""),r.uses.length?t("直接使用 ","Directly uses ")+r.uses.join(", "):t("独立证明","Standalone proof"),[link("../formal/sensing.html?id="+r.id,r.id+" ↗"),link(issue(r.issue),"#"+r.issue+" ↗")]);
  if(!DATA.lemmas.length)row("FL-003",t("误差感知","Error Sensing"),t("28 条既有引理，暂无社区证明。相关链接不产生复用积分。","28 existing lemmas. No community proofs yet. Related links earn no credit."),[link("../formal/sensing.html",t("查看引理 →","Browse lemmas →"))]);
}
function render(){translate();drawFlow();drawTargets();drawRecords()}
$("helpRate").oninput=slider;$("filter").onchange=drawRecords;
render();
if(["#LR01","#LR02"].includes(location.hash))$("LR01").scrollIntoView();

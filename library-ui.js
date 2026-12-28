"use strict";
const records=[...DATA.certificates,...DATA.references];
const projectLabel=p=>({"SP-001":"C-SP-001-Error-Sensing-Collision","SP-002":"C-SP-002-Window-Energy-Recovery","FL-003":"L-FL-003-Error-Sensing-Obstruction","TREE":"Research Tree"}[p]||p);
function pickInitial(){
  const byHash=records.find(c=>c.sha256===location.hash.slice(1));
  if(byHash)return byHash;
  if(location.hash==="#B09")return records.find(c=>c.candidate.case==="B09"&&c.eligible)||DATA.references.find(c=>c.candidate.case==="B09")||records[0];
  if(["#E99R","#LR02"].includes(location.hash))return records.find(c=>c.candidate.case==="E99R"&&c.eligible)||DATA.references.find(c=>c.candidate.case==="E99R")||records[0];
  const solvedSha=DATA.results.LR01?.sha256;
  return (solvedSha&&records.find(c=>c.sha256===solvedSha))||DATA.certificates.find(c=>c.eligible)||DATA.references[0];
}
let active=pickInitial();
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
function formatLean(c){
  const solved=DATA.results[c.goal];
  const bodyLine=solved
    ? "  -- "+t("已验收证明见 "+c.goal+".lean（@"+solved.user+" · #"+solved.issue+"）","Accepted proof in "+c.goal+".lean (@"+solved.user+" · #"+solved.issue+")")
    : "  skip -- "+t("只替换这一行并写入 proof.txt","replace only this body in proof.txt");
  return [
    "import Std",
    "namespace SensingLibrary",
    "theorem LR01 (h u p a b : Rat) (hp : 0 ≤ p) (hq : p ≤ 1)",
    "    (hs : 2 * h ≤ a + b)",
    "    (ha : (1 - p) * a ≤ u) (hb : (1 - p) * b ≤ u) :",
    "    (1 - p) * h ≤ u := by",
    bodyLine,
    "",
    "theorem application (p a b : Rat) (hp : 0 ≤ p) (hq : p ≤ 1)",
    "    (hs : 2 * "+c.half+" ≤ a + b)",
    "    (ha : (1 - p) * a ≤ "+c.rhs+") (hb : (1 - p) * b ≤ "+c.rhs+") :",
    "    "+c.target[0]+" < "+c.target[1]+" * p := by",
    "  have bound := LR01 "+c.half+" "+c.rhs+" p a b hp hq hs ha hb",
    "  grind",
    "end SensingLibrary"
  ].join("\n");
}
function drawHero(){
  const ready=DATA.certificates.filter(c=>c.goal==="LR01"&&c.eligible);
  const solved=DATA.results.LR01;
  $("lrEligibleCount").textContent=String(ready.length);
  const st=$("lrStatus");
  if(solved){
    st.className="lrPill ok";
    st.textContent=t("已首解 · @"+solved.user,"Solved · @"+solved.user);
  }else if(ready.length){
    st.className="lrPill ok";
    st.textContent=t("可立即证明 · 0 分练习","Ready for proof · 0 pts");
  }else{
    st.className="lrPill warn";
    st.textContent=t("待可用证书 · 0 分练习","Needs certificate · 0 pts");
  }
}
function drawTheorem(){
  const c=active,k=c.goal,r=DATA.results[k];
  const ready=DATA.certificates.filter(x=>x.goal===k&&x.eligible);
  const badge=$("lrGoalBadge");
  if(r){
    badge.className="lrPill ok";
    badge.textContent=t("已验收 · "+k+".lean","Verified · "+k+".lean");
  }else if(ready.length){
    badge.className="lrPill warn";
    badge.textContent=t("待证明 · 练习 0 分","Ready · 0 pt practice");
  }else{
    badge.className="lrPill ref";
    badge.textContent=t("待证书 · 练习 0 分","Needs certificate · 0 pts");
  }
  const banner=$("lrActiveBanner");banner.replaceChildren();
  const who=c.issue?(projectLabel(c.project)+" · "+c.candidate.case+" · #"+c.issue+" · @"+c.user)
    :(projectLabel(c.project)+" · "+c.candidate.case+" · "+t("参考算例","Reference example"));
  const stateTag=c.eligible?t("可用于 L-LR-001","Eligible for L-LR-001"):c.issue?t("未达应用门槛","Below gate"):t("未公开编号 · 仅示例","No Issue · Demo only");
  banner.append(
    node("strong","",who),
    node("span","mono","H = "+c.half+" · U = "+c.rhs+" · p ≥ "+pct(c)),
    node("span","lrTag"+(c.eligible?" ok":""),stateTag)
  );
  $("leanCode").textContent=formatLean(c);

  const lanesEl=$("lanes");lanesEl.replaceChildren();
  const goal=DATA.goals[k];
  for(const lane of goal.cases){
    const spec=DATA.lanes[lane],pool=ready.filter(x=>x.candidate.case===lane);
    const line=node("div","libLane"+(lane===c.candidate.case?" is-lane":""));
    line.append(
      link(sourcePage(lane),projectLabel(spec.project)+" · "+lane+" ↗"),
      node("span","",metric(lane)),
      node("strong","mono",(spec.den-spec.num)+"H > "+spec.den+"U → p > "+(100*spec.num/spec.den)+"%"),
      node("small","",pool.length+t(" 份达标证书"," eligible"))
    );
    lanesEl.append(line);
  }

  const targets=$("targets");targets.replaceChildren();
  if(r){
    const used=ready.find(x=>x.sha256===r.sha256)||records.find(x=>x.sha256===r.sha256);
    const usedLabel=used?(used.candidate.case+" #"+r.source):("#"+r.source);
    const p=node("p","",t("已验收首解：","Accepted proof: ")+"@"+r.user+" · #"+r.issue+" ← "+usedLabel);
    const acts=node("div","libActions");
    acts.append(link(k+".lean",t("下载 Lean 证明 ↗","Lean proof ↗"),"btn primary"),link(issue(r.issue),"Issue #"+r.issue+" ↗","btn"),link("LIBRARY.md",t("验算协议","Protocol")));
    targets.append(p,acts);
  }else{
    const targetCert=c.eligible?c:(ready[0]||null);
    const cmd=targetCert
      ? "python -I library.py "+k+" --source "+targetCert.issue+"\npython -I library.py "+k+" --source "+targetCert.issue+" --proof proof.txt"
      : "python -I library.py "+k+" --search B09 --live";
    const box=node("div","lrCmdBox");
    const pre=node("pre","",cmd);pre.className="lrCmd";
    const acts=node("div","libActions");
    const copy=node("button","primary",t("复制本地命令","Copy local command"));copy.type="button";
    const status=node("span","lrCmdNote","");status.setAttribute("role","status");
    copy.onclick=async()=>{
      try{
        await navigator.clipboard.writeText(cmd);
        status.textContent=t("已复制命令","Copied");
      }catch{
        status.textContent=t("请手动复制上方命令","Copy command above");
      }
    };
    acts.append(copy,link("join.txt",targetCert?t("Agent 指引 ↗","Agent guide ↗"):t("寻找证书 ↗","Find certificate ↗"),"btn"),link("LIBRARY.md",t("验算协议","Protocol")),status);
    box.append(node("p","lrFine",targetCert
      ? t("在本地克隆仓库并编写 proof.txt（仅填 by 后的策略正文），然后运行：","Clone the repo, put only the tactics after by in proof.txt, and run:")
      : t("暂无公开达标证书，可先本地搜索达标构造：","No public eligible certificate yet; search locally first:")),
      pre,acts);
    targets.append(box);
  }
}
function slider(){
  const p=Number($("helpRate").value);
  note("rate",p.toFixed(1)+"%");
  const fails=(1000-Math.round(p*10))*active.half>1000*active.rhs;
  const floorPct=Math.min(100,active.floor_ppm/10000);
  if($("lrForbidden"))$("lrForbidden").style.width=floorPct.toFixed(2)+"%";
  if($("lrMarker"))$("lrMarker").style.left=Math.max(0,Math.min(100,p)).toFixed(2)+"%";
  note("verdict",fails
    ? t("帮助不足。至少一个输入的期望误差必定超出预算。","Too little help. At least one expected error must exceed the budget.")
    : t("通过这项必要条件。能否实现恢复仍需其他证据。","This necessary condition holds. Recovery is still unproven."),fails);
}
function drawFlow(){
  const c=active,k=c.goal,lane=c.candidate.case;
  $("channels").replaceChildren();
  for(const ref of DATA.references){
    const key=ref.candidate.case;
    const button=node("button","",projectLabel(ref.project)+" · "+key);button.type="button";
    button.setAttribute("aria-pressed",String(key===lane));
    button.onclick=()=>{
      const best=DATA.certificates.find(x=>x.candidate.case===key&&x.eligible)||DATA.certificates.find(x=>x.candidate.case===key)||ref;
      selectCert(best);
    };
    $("channels").append(button);
  }
  const flow=$("flow");flow.replaceChildren();
  function step(title,value,desc,a){
    if(flow.children.length)flow.append(node("span","libArrow","↓"));
    const div=node("div","libStep");
    div.append(node("span","",title),node("strong","",value),node("small","",desc),a);flow.append(div);
  }
  step(projectLabel(c.project)+" · "+(c.issue?"#"+c.issue:t("参考构造","Reference")),c.candidate.case,metric(lane),
       link(c.issue?issue(c.issue):sourcePage(lane),c.issue?"@"+c.user+" ↗":t("查看信号族 ↗","Signal family ↗")));
  step(t("数值证书 · 微单位","Certificate · micro-units"),"H = "+c.half,t("半距离下界，预算上界 U = ","Half-distance floor, budget ceiling U = ")+c.rhs,
       link(c.sha256+".json",c.sha256.slice(0,12)+"… ↗"));
  const r=DATA.results[k],solved=r?.sha256===c.sha256;
  step("L-FL-003 · "+(c.issue?"L-LR-001":t("示例","Example")),"p ≥ "+pct(c),t("必要下界 1 − U/H，向下取整","Necessary floor 1 − U/H, rounded down"),
       c.issue?(solved?link(k+".lean",t("下载已验收证明 ↗","Accepted proof ↗")):link("#LR01",t("代入上方定理 ↑","Shown in theorem ↑"))):
       link("Example"+lane+".lean",t("整数算例 · Lean ↗","Integer example · Lean ↗")));
  slider();
}
const libQuery=new URLSearchParams(location.search);
let selectedLemma=DATA.lemmas.find(r=>r.id===libQuery.get("lemma"));
const projectFilter=selectedLemma?.project||libQuery.get("project");
if(Array.from($("filter").options).some(o=>o.value===projectFilter))$("filter").value=projectFilter;
function drawTreeLinks(){
  const cards=$("treeCards");cards.replaceChildren();
  for(const r of DATA.research_tree.roots){
    const box=node("div","libEntry"),body=node("div","");
    const lang=en?"en":"zh",actions=node("div","libActions");
    const goals=t("已验收证明目标 ","Verified tree proofs ")+r.solved_targets+"/"+r.total_targets;
    const detail=r.prerequisites.length?r.prerequisites[0]+"–"+r.prerequisites.at(-1)+" · "+goals+" · "+
        t("已验收前置引理 ","Verified prerequisites ")+r.verified+"/"+r.prerequisites.length+" · "+
        t("实际直接引用 ","Direct proof uses ")+r.direct_uses:
        goals+" · "+t("不依赖 ED 前置引理","No ED prerequisites");
    body.append(link("../"+r.page+"&lang="+lang,r.id+" · "+t(...r.title)+" →"),node("small","",detail));
    if(r.solved_targets)actions.append(link("?project=TREE&lang="+lang+"#records",t("研究树证明 →","Tree proofs →")));
    if(r.prerequisites.length)actions.append(link("?project=FL-005&lang="+lang+"#records",t("前置引理 →","Prerequisite lemmas →")));
    else actions.append(link("../"+r.original+"?lang="+lang,t("阅读原题 →","Original question →")),link("../"+r.tree_source,"Lean ↗"));
    box.append(body,actions);cards.append(box);
  }
}
function drawRecords(){
  const list=$("entries"),filter=$("filter").value;list.replaceChildren();
  function row(project,title,desc,links,isActive=false){
    if(filter&&project!==filter)return;
    const el=node("div","libEntry"+(isActive?" is-active":"")),body=node("div",""),buttons=node("div","libActions");
    body.append(node("span","mono",projectLabel(project)+"   /   "+title),node("small","",desc));buttons.append(...links);
    el.append(body,buttons);list.append(el);
  }
  for(const c of records){
    const isActive=c.sha256===active.sha256;
    const view=node("button",isActive?"primary":"",isActive?t("正在预览","Previewing"):t("代入定理预览","Load in theorem"));
    view.type="button";
    view.onclick=()=>{selectCert(c);history.replaceState(null,"","#"+c.sha256);$("LR01").scrollIntoView()};
    const who=c.issue?"@"+c.user+" · #"+c.issue:t("参考 · 不计分","Reference · unscored");
    const used=DATA.results[c.goal]?.sha256===c.sha256;
    const state=c.issue?(used?t("已复用","Reused"):c.eligible?t("可用于 L-LR-001","Eligible"):t("未达门槛","Below threshold")):t("整数算例","Integer example");
    row(c.project,c.candidate.case+" · "+who+(c.issue?(c.record?t(" · 刷新纪录"," · Record"):t(" · 仅入库"," · Library only")):""),
      metric(c.candidate.case)+" · "+state+" · H="+c.half+", U="+c.rhs+" · "+c.sha256.slice(0,12)+"…",
      [view,link(c.sha256+".json","JSON ↗"),c.issue?link(issue(c.issue),"#"+c.issue+" ↗"):link("Example"+c.candidate.case+".lean","Lean ↗")],
      isActive);
  }
  for(const r of Object.values(DATA.results)){
    row("FL-003",r.id+" · @"+r.user,t("直接使用证书 #","Direct certificate #")+r.source+" · "+r.sha256.slice(0,12)+"…",
      [link(issue(r.source),"#"+r.source+" ↗"),link(issue(r.issue),"#"+r.issue+" ↗"),link(r.id+".lean","Lean ↗")]);
  }
  for(const r of DATA.research_tree.proofs||[]){
    row("TREE",r.id+" · @"+r.user,t(...r.title)+" · "+(r.points?r.points+t(" 分"," pts"):t("练习 · 不计分","Practice · no points")),
      [link("../"+r.page+"&lang="+(en?"en":"zh"),r.id+" →"),link(issue(r.issue),"#"+r.issue+" ↗"),link("../"+r.proof,"Lean ↗")]);
  }
  const ordered=selectedLemma?[selectedLemma,...DATA.lemmas.filter(r=>r!==selectedLemma)]:DATA.lemmas;
  for(const r of ordered){
    const refs=DATA.research_tree.links.filter(e=>e.source===r.id);
    const links=[link("../"+r.page,r.id+" ↗"),link(issue(r.issue),"#"+r.issue+" ↗"),link("../"+r.proof,"Lean ↗")];
    const text=[t(...r.title),r.uses.length?t("直接使用 ","Directly uses ")+r.uses.join(", "):t("独立证明","Standalone proof")];
    if(r.used_by.length)text.push(t("被引用于 ","Used by ")+r.used_by.join(", "));
    if(refs.length)text.push(t("供研究树参考","Suggested in the tree"));
    for(const e of refs)links.push(link("../tree/index.html?node="+e.target,e.target+" →"));
    row(r.project,r.id+" · @"+r.user+(r.practice?t(" · 练习"," · Practice"):""),text.join(" · "),links,r===selectedLemma);
  }
  if(!list.children.length)list.append(node("p","",t("当前项目暂无通过验收的证明。","No verified proofs for this project yet.")));
}
function selectCert(c){
  active=c;drawTheorem();drawFlow();drawRecords();
}
function render(){translate();drawHero();drawTheorem();drawFlow();drawTreeLinks();drawRecords()}
$("helpRate").oninput=slider;$("filter").onchange=()=>{
  selectedLemma=null;
  const u=new URL(location.href);u.searchParams.delete("lemma");
  if($("filter").value)u.searchParams.set("project",$("filter").value);else u.searchParams.delete("project");
  u.hash="records";history.replaceState(null,"",u);drawRecords();
};
render();
if(["#LR01","#LR02"].includes(location.hash))$("LR01").scrollIntoView();
else if(location.hash==="#goals")$("goals").scrollIntoView();
else if(location.hash==="#records")$("records").scrollIntoView();

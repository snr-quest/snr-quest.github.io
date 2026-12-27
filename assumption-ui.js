"use strict";
const initialCase=new URLSearchParams(location.search).get("case")||"A32";
const nfLabels={
  known:["已知 · 相对 · 等幅","Known · relative · flat"],
  free:["未知 · 相对 · 等幅","Unknown · relative · flat"],
  absolute:["已知 · 绝对 · 等幅","Known · absolute · flat"],
  control:["未知 · 绝对 · 等幅","Unknown · absolute · flat"],
  decay:["未知 · 相对 · 1/D","Unknown · relative · 1/D"],
  fresnel:["未知 · 相对 · 1/D · 二阶","Unknown · relative · 1/D · quadratic"]
};
const labels={
  G:[["已知","Known"],["未知","Unknown"]],
  P:[["相对","Relative"],["绝对","Absolute"]],
  A:[["等幅","Flat"],["1/D","1/D"]],
  W:[["二阶","Quadratic"],["球面波","Spherical"]]
};
const percent=v=>(v/10000).toFixed(4)+"%";
const boundText=x=>(x*1e6).toFixed(2);
let track,pair,move=null,claims=[],syncedAt=0;

function selectCase(key,obj){
  track=DATA.cases.find(x=>x.id===key)||DATA.cases[0];
  const chosen=obj||track.best?.candidate||track.reference;
  pair={...chosen,a:[...chosen.a],b:[...chosen.b]};
  move=null;
  if(location.protocol!=="file:"){
    const u=new URL(location.href);
    u.searchParams.set("case",track.id);
    history.replaceState(null,"",u);
  }
  note("joinFeedback","");$("joinManual").hidden=true;
  render();
}
function switches(){
  $("factors").replaceChildren();$("ranges").replaceChildren();
  for(const [letter,g] of Object.entries(DATA.groups)){
    const btn=node("button","nfFactor");
    btn.dataset.factor=letter;
    btn.setAttribute("aria-pressed",String(letter===track.group));
    btn.append(node("b","",letter+" · "+t(...g.title)),node("span","",t(...g.change)));
    btn.onclick=()=>selectCase(letter+track.id.slice(1));
    $("factors").append(btn);
  }
  for(const row of DATA.cases.filter(x=>x.group===track.group)){
    const btn=node("button","",row.distances.length===1?row.distances[0]+"λ":t("三点联合","All three"));
    btn.dataset.case=row.id;
    btn.setAttribute("aria-pressed",String(row===track));
    btn.onclick=()=>selectCase(row.id);
    $("ranges").append(btn);
  }
}
function drawChart(result){
  $("comparison").replaceChildren();
  for(const [i,x] of result.rows.entries()){
    const block=node("div","nfStep"),head=node("div","between");
    const title=t(...labels[track.group][i%2]);
    const text=x.a===x.b?t("持平","Tie"):(x.a<x.b?"A":"B")+t(" 更小"," lower");
    head.append(node("strong","",x.distance+"λ · "+title),node("span","nfWinner",text));
    block.append(head);
    for(const key of ["a","b"]){
      const bar=node("div","nfBar "+key),rail=node("div","nfRail"),fill=node("div","");
      fill.style.width=(100*x[key]/Math.max(x.a,x.b))+"%";
      rail.append(fill);
      bar.append(node("b","",key.toUpperCase()),rail,node("span","mono",boundText(x[key])));
      block.append(bar);
    }
    $("comparison").append(block);
  }
}
function drawEvidence(){
  $("evidenceRows").replaceChildren();
  for(const [letter,g] of Object.entries(DATA.groups)){
    const row=node("div","nfEvidence"),btn=node("button","",letter+" · "+t(...g.title));
    btn.onclick=()=>{selectCase(letter+track.id.slice(1));$("factors").scrollIntoView({block:"start"})};
    const n=DATA.cases.filter(x=>x.group===letter&&x.improvements>0).length;
    const state=node("div","",t("有数值反例","Numerical reversals"));
    state.append(node("small","",n+"/4 "+t("项已改进","improved")));
    row.append(btn,state,node("span","",t(...g.evidence)));
    $("evidenceRows").append(row);
  }
}
function drawControl(){
  const d=Number($("demoRange").value);
  const table=$("controlRows");
  table.replaceChildren();
  const head=node("div","");
  head.append(node("b","",t("复增益 · 相位 · 幅度","Gain · phase · amplitude")),node("b","","A"),node("b","","B"),node("b","",t("优选","Pick")));
  table.append(head);
  const vals={};
  for(const [model,label] of Object.entries(nfLabels)){
    const row=node("div",model==="free"||model==="control"?"nfHighlight":"");
    const [a,b]=vals[model]=[DATA.demo.a,DATA.demo.b].map(x=>nfVariance(nfInfo(x,d,model)));
    row.append(node("span","",t(...label)),node("span","mono",boundText(a)),node("span","mono",boundText(b)),node("b","",a<b?"A":b<a?"B":"="));
    table.append(row);
  }
  const matches=vals.free.every((v,i)=>v===vals.control[i]);
  note("controlResult",matches?t("两行高亮值一致。未标二阶的行均用球面波，单位为 10⁻⁶ rad²。","The highlighted rows match. All rows use spherical phase except the quadratic row. Units are 10⁻⁶ rad²."):t("对照检查失败。","Control failed."),!matches);
  const path=Math.sqrt(d*d-16*d+256);
  const level=(20*Math.log10(d/path)).toFixed(3);
  const error=Math.abs(2*Math.PI*(8-96/d-d+path)).toFixed(3);
  note("endpointTest",t("在 "+d+"λ 处，1/D 模型预测末端阵元比首端高 "+level+" dB。两种波前在末端的未折叠相位差为 "+error+" rad。这两项预测可用校准数据检验。",
    "At "+d+"λ, the 1/D model predicts "+level+" dB more amplitude at the last site than at the first. The unwrapped phase difference between wavefront models there is "+error+" rad. These predictions can be checked against calibrated data."));
  note("demoSites","A = "+JSON.stringify(DATA.demo.a)+"\nB = "+JSON.stringify(DATA.demo.b));
}
function drawLive(){
  const now=Date.now()/1000;
  const fresh=now-syncedAt<180;
  const active=sessionView(claims,now,DATA.ttl).view.find(x=>x.task===DATA.task&&x.online&&x.seed===track.id);
  note("claimStatus",track.id+" · "+(!fresh?t("认领前会核对活动区","Checked before claiming"):
    active?t("认领中 @","Claimed by @")+active.user:t("可认领 · 5 分钟无心跳释放","Available · 5 min lease")));
  $("joinCopy").disabled=!!(fresh&&active);
}
async function syncCases(){
  if(!online||document.hidden)return;
  try{
    const response=await fetch(DATA.comments_url,{credentials:"omit",cache:"no-store"});
    if(!response.ok)throw Error("claims");
    claims=(await response.json()).map(x=>parseSession(x,DATA.repo,DATA.hub)).filter(Boolean);
    syncedAt=Date.now()/1000;
  }catch{syncedAt=0}
  drawLive();
}
function render(){
  translate();switches();
  const group=DATA.groups[track.group];
  const result=assumptionCheck(pair),best=track.best?.value??track.floor;
  note("contrast",t(...group.change));note("caseId","C-MA-004-Amplitude-Phase-Shortcuts / "+track.id);
  note("fixed",t("固定条件 · ","Fixed · ")+t(...group.fixed));
  note("why",t(...group.why));
  drawChart(result);drawSites();drawControl();drawEvidence();drawLive();
  note("margin",percent(result.ppm));
  note("trackName",track.id+" · "+result.ppm+" ppm");
  note("crStatus",result.ppm>best?t("超过当前纪录 · 可提交","Record candidate · Eligible"):
      result.ppm>0?t("有反转 · 未超过当前纪录","Reversal · No new record"):
      t("未达到指定方向的反转","Requested reversal not achieved"));
  note("bestMark",t("当前最佳 ","Best ")+percent(best)+t(" · 基准 "," · Reference ")+percent(track.floor));
  note("scopeNote",track.distances.length===1?t("入门任务 · 在 ","Single range · ")+track.distances[0]+t("λ 处提高两种模型中较小的相对优势。","λ. Increase the smaller relative advantage."):
    t("进阶任务 · 同一对布局在 32λ、64λ 和 128λ 上均须反转。仅检查这三个点。","Combined task · One pair must reverse at 32λ, 64λ and 128λ. Only these points are checked."));
  note("author",track.improvements+t(" 次已验算改进 · 署名不计分"," verified improvements · No points"));
  if(track.best){
    const a=node("a",""," @"+track.best.user+" #"+track.best.issue);
    a.href=repoURL+"/issues/"+track.best.issue;$("author").append(" · ",a);
  }
  $("pairData").value=JSON.stringify(pair);
  note("pairStatus","");
  $("promptFile").href="@SNR_SITE@"+track.prompt;
  $("specFile").href="@SNR_SITE@"+track.spec;
  note("localCmd","python -I assume.py --case "+track.id+" --trials 5000");
}
$("demoRange").onchange=drawControl;
$("swap").onclick=()=>{[pair.a,pair.b]=[pair.b,pair.a];move=null;render()};
$("loadBest").onclick=()=>selectCase(track.id);
$("loadRef").onclick=()=>selectCase(track.id,track.reference);
$("restorePair").onclick=()=>{$("pairData").value=JSON.stringify(pair);note("pairStatus","")};
$("applyPair").onclick=()=>{
  try{
    const raw=$("pairData").value;
    if(new TextEncoder().encode(raw).length>1024||(raw.match(/:/g)||[]).length!==4)throw Error();
    const obj=JSON.parse(raw);
    const result=assumptionCheck(obj);
    selectCase(obj.case,obj);
    note("pairStatus",obj.case+" · "+result.ppm+" ppm · "+t("本地验算完成","Checked locally"));
  }catch{
    note("pairStatus",t("请检查任务 ID 和布局。每行必须有 12 个严格递增的整数，包含 0 和 32。","Check case ID and sites. Use 12 increasing integers per array including 0 and 32."),true);
  }
};
$("joinCopy").onclick=()=>copyClaim($("promptFile").href,track.id+" · ");
$("copyLocal").onclick=()=>{
  const link=$("promptFile").href;
  return copyClaim(link,track.id+" · ",t("请读 "+link+"，只做 "+track.id+"，本地搜索并复算。返回候选 JSON、各项优势和验算结果。禁止认领或公开提交。",
    "Read "+link+" and search only "+track.id+" locally. Return JSON, individual margins and verification. No claims or public writes."));
};
selectCase(initialCase);
syncCases();
if(online){
  setInterval(syncCases,90000);
  setInterval(()=>{if(!document.hidden)drawLive()},15000);
  document.addEventListener("visibilitychange",()=>{if(!document.hidden)syncCases()});
}

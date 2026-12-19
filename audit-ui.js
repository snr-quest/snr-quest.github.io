"use strict";
const requestedID=(new URLSearchParams(location.search).get("id")||"").toUpperCase();
const keys=Object.keys(DATA.kinds);
const codeFor=(k,n)=>k+String(n).padStart(2,"0");
const ids=keys.flatMap(k=>DATA.cases.map(r=>codeFor(k,r.case)));
let selected=ids.includes(requestedID)?requestedID:"A22";
let localResult=null;
const getRow=()=>DATA.cases[Number(selected.slice(1))-1];
const unit=x=>(x/DATA.scale).toFixed(9);
const complexText=(a,b)=>unit(a)+(b<0?" − ":" + ")+unit(Math.abs(b))+"i";
const percent=ppm=>(ppm/10000).toFixed(4)+"%";
const winner=mask=>DATA.order.filter((_,s)=>mask>>s&1).join(" / ");
const names={
  A:["算出同层两单元的复数混合差 Δ。只需加减，保留输入的整数单位。","Subtract the two single flips from 11 plus 00. Keep the integer IQ units."],
  B:["在每组复读数误差半径为 0.002 时，算出可加模型最坏误差的保守下界。","Find the worst-case fit error lower bound for any additive model with a reading error radius of 0.002."],
  C:["对每种配置累加往返波，恢复四个复信道。验算器会直接求逆复核。","Sum the returning waves in each state to reconstruct all four complex channels. The verifier uses a direct inverse."],
  D:["在含反射网络中找出全部最优配置。计算沿用单向模型所选 10 的相对功率损失。","Find every best state with reflections and the relative power loss of retaining the single-pass choice 10."],
  E:["按 1° 步长扫描 0° 至 179°。统计有损失的相位数，找出最大损失及首次出现的角度。","Sweep 0° to 179° in 1° steps. Count phases with positive ppm loss and locate the first peak."]
};
const formats={
  A:["data = [Δ 实部, Δ 虚部]，按 11 − 10 − 01 + 00 计算，单位 10⁻⁹。","data = [Re Δ, Im Δ] in 10⁻⁹ units. Compute 11 − 10 − 01 + 00."],
  B:["data = [下界]，取 max(0, |Δ|/4 − 0.002) 的 10⁻⁹ 单位数，向下取整。","data = [bound]. Floor max(0, |Δ|/4 − 0.002) in 10⁻⁹ units."],
  C:["data = [实部, 虚部, …]，依次为 00、01、10、11，共 8 个整数，四舍五入到 10⁻⁹。","data = [real, imaginary, …] for 00, 01, 10, 11. Round each of the 8 values in 10⁻⁹ units."],
  D:["data = [最优掩码, 损失 ppm]。最优状态按 00、01、10、11 分别取 1、2、4、8，求和。损失为 ⌊10⁶(1 − P₁₀/P最大)⌋。","data = [best mask, loss ppm]. Sum 1, 2, 4, 8 for winning states 00, 01, 10, 11. Loss = ⌊10⁶(1 − P₁₀/Pmax)⌋."],
  E:["data = [损失 ≥ 1 ppm 的相位数, 最大整数损失 ppm, 首个峰值角度]。每个相位沿用 D 的量化规则。","data = [count with loss ≥ 1 ppm, peak integer loss ppm, earliest peak angle]. Apply D at every phase."]
};
function setID(id){
  selected=id;
  if(location.protocol!=="file:"){
    const url=new URL(location.href);url.searchParams.set("id",id);
    history.replaceState(null,"",url);
  }
  showJob(true);showPool();showTrial();
}
function showPool(){
  const kind=selected[0],map=$("matrix"),metric=$("metric").value;
  const focused=document.activeElement?.dataset?.auditButton;
  $("families").replaceChildren();
  for(const k of keys){
    const btn=node("button","kind");
    btn.dataset.auditButton=k;
    btn.setAttribute("aria-pressed",String(k===kind));
    btn.append(node("b","mono",k),node("span","",t(...DATA.kinds[k])),node("small","mono","×36"));
    btn.onclick=()=>setID(k+selected.slice(1));
    $("families").append(btn);
  }
  map.replaceChildren(node("span",""));
  for(let x=0;x<6;x++)map.append(node("span","axisTick",String(x/8)));
  const values=DATA.cases.map(row=>metric==="decision"?simChoice(row.iq)[1]:simBound(row.iq,DATA.epsilon));
  const top=Math.max(...values),count=values.filter(v=>v>0).length;
  const label=v=>metric==="decision"?percent(v):(v/DATA.scale).toFixed(5);
  for(const [j,row] of DATA.cases.entries()){
    if(j%6===0)map.append(node("span","axisTick",String(row.p)));
    const id=codeFor(kind,row.case);
    const cell=node("button","mapCell mono",id.slice(1));
    const level=Math.ceil(5*values[j]/top);
    cell.classList.add("tone"+level);
    cell.dataset.auditButton=id.slice(1);
    cell.setAttribute("aria-pressed",String(id===selected));
    cell.title=id+" · p="+row.p+" · k="+row.k+" · "+label(values[j]);
    cell.setAttribute("aria-label",cell.title);
    cell.onclick=()=>setID(id);
    map.append(cell);
  }
  if(focused)document.querySelector('[data-audit-button="'+focused+'"]')?.focus({preventScroll:true});
  $("scaleKey").replaceChildren();
  {
    $("scaleKey").append(node("span","","0"),node("i","ramp"),node("span","",label(top)));
    note("mapCaption",t("30° 合成预览 · ","30° preview · ")+count+"/36 "+(metric==="decision"?
      t("组损失 ≥ 1 ppm","cases lose ≥ 1 ppm"):t("组误差下界为正","positive error bounds")));
  }

}
function showJob(reset){
  const kind=selected[0],row=getRow();
  note("taskID",selected);note("selected",selected);
  note("taskStatus",t("仅本地练习","Practice only"));
  note("jobTitle",t(...DATA.kinds[kind]));
  note("params","p = "+row.p+"  ·  k = "+row.k+"  ·  φ = "+(kind==="E"?"0–179":"30")+"°");
  note("instruction",t(...names[kind]));
  note("pointBound",unit(simBound(row.iq,DATA.epsilon)));
  note("pointLoss",percent(simChoice(row.iq)[1]));
  $("inputLink").href="tasks/"+selected+".json";
  $("permalink").href="practice.html?id="+selected+"&lang="+t("zh","en")+"#tasks";
  note("command","python -I audit.py --offline --id "+selected);
  note("format",t(...formats[kind]));
  if(reset){
    $("jobManual").hidden=true;note("jobFeedback","");
    $("certificate").value=JSON.stringify({task:DATA.task,id:selected,data:[]});
    resetCheck();
  }
}
function showTrial(){
  const iq=getRow().iq,base=DATA.cases[0].iq;
  const powers=(vals,i)=>(vals[2*i]**2+vals[2*i+1]**2)/DATA.scale**2;
  const top=Math.max(...[0,1,2,3].flatMap(i=>[powers(base,i),powers(iq,i)]));
  $("readings").replaceChildren();
  for(const [i,state] of DATA.order.entries()){
    const row=node("div","iqRow"),bars=node("div","iqBars");
    for(const vals of [base,iq]){
      const bar=node("i",""),power=powers(vals,i);
      bar.style.width=(power/top*100)+"%";bar.title="P = "+power.toFixed(9);bars.append(bar);
    }
    row.append(node("b","mono",state),bars,node("span","mono",complexText(iq[2*i],iq[2*i+1])));
    $("readings").append(row);
  }
  const [mask,loss]=simChoice(iq);
  note("conclusion",t("最优配置 ","Best setting ")+"10 → "+winner(mask)+" · "+t("沿用 10 损失 ","Loss at 10 ")+percent(loss));
}
function resetCheck(){
  note("verdict","");$("save").disabled=true;localResult=null;
}
function checkCertificate(){
  resetCheck();
  try{
    const raw=$("certificate").value;
    if(!verifySim(DATA.task,selected,getRow(),DATA.epsilon,raw)){
      note("verdict",t("数值不符。请核对顺序、单位和取整规则。","Mismatch. Check order, units and rounding."),true);return;
    }
    localResult=JSON.stringify(JSON.parse(raw));
    $("save").disabled=false;
    note("verdict",t("本地验算通过。仅限指定合成网络，未公开提交。","Local check passed for this synthetic network. Nothing posted."));
  }catch{
    note("verdict",t("请检查 JSON 格式、题号和整数数组。","Check JSON, task ID and integer array."),true);
  }
}
function loadReadings(){
  $("customIQ").value=DATA.order.map((s,i)=>getRow().iq.slice(2*i,2*i+2).map(unit).join(", ")).join("\n");
  note("customResult","");
}
function checkReadings(){
  const vals=$("customIQ").value.trim().split(/[\s,，]+/).map(x=>x?Number(x):NaN),epsilon=$("epsilon").valueAsNumber;
  if(vals.length!==8||!vals.every(Number.isFinite)||!Number.isFinite(epsilon)||epsilon<0){
    note("customResult",t("请输入 8 个有限实数和非负误差半径。","Use eight finite numbers and a nonnegative radius."),true);return;
  }
  const magnitude=Math.hypot(...simDelta(vals)),bound=Math.max(0,magnitude/4-epsilon);
  if(!Number.isFinite(magnitude)){note("customResult",t("输入超出范围。","Values out of range."),true);return}
  note("customResult","|Δ| ≈ "+magnitude.toPrecision(6)+" · "+t("下界约 ","Bound ≈ ")+bound.toPrecision(6)+
       (bound>0?t("。请独立核实误差与相位校准。"," Check uncertainty and phase calibration."):t("。证据不足。"," Inconclusive.")));
}
function render(){
  const first=!$("selected").textContent;
  translate();showPool();showJob(first);showTrial();note("customResult","");
  $("jobManual").hidden=true;note("jobFeedback","");
  if(!first&&$("verdict").textContent)checkCertificate();
}
$("metric").onchange=showPool;
$("nextTask").onclick=()=>setID(ids[(ids.indexOf(selected)+1)%ids.length]);
$("copyOne").onclick=()=>{
  const line=t("只完成 SIM 子任务 ","Only complete SIM task ")+selected+" (--id "+selected+"). ";
  copyClaim(joinLink.href,selected+" · ",line+localPrompt(),"job");
};
$("certificate").oninput=resetCheck;
$("verify").onclick=checkCertificate;
$("example").onclick=()=>{
  $("certificate").value=JSON.stringify({task:DATA.task,id:selected,data:simSolve(selected[0],getRow(),DATA.epsilon)});
  checkCertificate();
};
$("save").onclick=()=>{
  if(!localResult)return;
  const a=node("a","");
  a.href=URL.createObjectURL(new Blob([localResult+"\n"],{type:"application/json"}));
  a.download=selected+".json";a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1000);
};
$("reloadIQ").onclick=loadReadings;$("compute").onclick=checkReadings;
$("customIQ").oninput=$("epsilon").oninput=()=>note("customResult","");
function localPrompt(){return t("请读取 ","Read ")+joinLink.href+t(" 并在本地复算一题。不要公开提交。"," and run one offline exercise. Do not publish.");}
$("joinCopy").onclick=()=>copyClaim(joinLink.href,"",localPrompt());
render();loadReadings();

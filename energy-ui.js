"use strict";
let current=DATA.demo.candidate;
const ref=id=>DATA.cases.find(r=>r.candidate.case===id).candidate;
const pct=n=>(n/1e4).toFixed(4)+"%",num=n=>(n/1e6).toFixed(6);
const metric=(id,n)=>id.endsWith("Q")?pct(n):num(n);
const record=id=>DATA.records.filter(r=>r.case===id&&r.role==="challenger").at(-1);

function drawPulse(w,d){
  const svg=$("trace");
  svg.replaceChildren();
  function add(tag,attrs,label=""){
    const e=document.createElementNS(svg.namespaceURI,tag);
    for(const [k,v] of Object.entries(attrs))e.setAttribute(k,v);
    e.textContent=label;svg.append(e);
  }
  add("rect",{x:100,y:8,width:400,height:166,fill:"#d6ebdd"});
  add("path",{d:"M0 91H600 M100 8V174 M500 8V174",fill:"none",stroke:"#6f9585","stroke-dasharray":"4 3"});
  let line="";
  for(let i=0;i<=1200;i++){
    const t=(i-600)*Math.PI/20,y=(t?Math.sin(d*t)/(d*t):1)**2*Math.cos(w*t);
    line+=(i?"L":"M")+i/2+" "+(91-78*y).toFixed(3);
  }
  add("path",{d:line,stroke:"#075e50","stroke-width":2,fill:"none"});
  for(const [x,str] of [[100,"−30T"],[300,"0"],[500,"30T"]])
    add("text",{x,y:195,"text-anchor":"middle",fill:"#37554a"},str);
}
function replayEnergy(){
  const r=energyReplay(current);
  note("cosE",pct(r.checks[0]));note("sinE",pct(r.checks[1]));
}
function candidate(x){
  $("candidate").value=JSON.stringify(x);
  note("feedback","");
  try{energyCheck(x,DATA,true);$("toAccount").hidden=false}
  catch{$("toAccount").hidden=true}
}
function display(x){
  current=x;
  const id=x.case,level=DATA.limits[id],q=id.endsWith("Q"),[w,d,a]=x.shape;
  const r=energyScore(x,DATA),floor=energyFloor(x,DATA);
  const valid=r.energy>=level*10000&&r.value>0;
  note("caseId",id);
  for(const b of $("levels").children)b.setAttribute("aria-pressed",b.value==level);
  $("phase").setAttribute("aria-pressed",q);$("raw").setAttribute("aria-pressed",!q);
  $("oddRow").hidden=q;$("best").hidden=!record(id);
  note("explain",q?t("均匀随机相位，量化后只看 61 个码。检验采样 RMSE 超过定理 3 右端的概率。","Uniform phase, 61 quantized codes. Bound the probability that sample RMSE exceeds the Theorem 3 RHS."):
    t("原始残差完全相同。检验两信号的全时域 L² 半距离除以 √61 后，能超过误差界多少。","Identical raw residuals. How far does the whole-line L² half-distance divided by √61 exceed the bound?"));
  note("caption",t("绿色区域为积分窗口。曲线只画偶分量 F，不含奇扰动。","Shading marks the integration window. The curve shows only the even component F.")+" 4d/ω = "+(4000*d/w).toFixed(1)+"%");
  $("carrier").value=w;$("width").value=d;$("odd").value=a||1;
  note("wc",(w/1e5).toFixed(5));note("dw",(d/1e4).toFixed(4));note("oa",pct(a));
  note("params","[ω₀, Ω] = ["+((w-20*d)/1e5).toFixed(5)+", "+((w+20*d)/1e5).toFixed(5)+"]");
  drawPulse(w/1e5,d/1e4);
  const pair=DATA.witnesses[x.shape.join()];
  $("numerical").hidden=!pair;
  if(pair){
    note("minShare","≈ "+(100*pair.min_share).toFixed(4)+"%");
    note("maxDiff",pair.max_difference.toExponential(2));
  }
  note("target","η ≥ "+level+"%");
  note("verdict",valid?t("满足条件","Qualified"):t("未通过","Outside bounds"),!valid);
  note("label",q?t("超界概率下界","Failure probability ≥"):t("连续误差超界余量下界","Continuous gap ≥"));
  note("margin",valid?metric(id,r.value):"—");
  note("energy",pct(r.energy));note("rhs",num(r.rhs));
  note("auxLabel",q?t("残差 / 量化步长 ≤","Residual / step ≤"):t("归一化半距离 ≥","Scaled half-distance ≥"));
  note("aux",num(q?r.step_ratio:r.half));
  note("bestMark",t("本档提交须超过 ","Submissions must beat ")+metric(id,floor));
  note("notice",!valid?r.energy<level*10000?t("能量下界不足，试着增大 d。","Energy floor too low. Try increasing d."):
    t("量程、码数或误差间距未通过。","Range, code count or separation check failed."):
    r.value>floor?t("超过当前纪录，可展开下方验算并提交。","Beats the record. Expand below to check and submit."):
    t("构造成立。调整参数或搜索更强的下界。","Valid construction. Adjust parameters or search for a stronger bound."),!valid);
  note("command","python -I window_energy.py --case "+id+" --trials 256");
  joinLink.href=new URL(id+".txt",DATA.join).href;joinLink.textContent=id+".txt";
  $("joinManual").hidden=true;note("joinFeedback","");
  note("cosE","—");note("sinE","—");
  candidate(x);
}
function selectCase(id){display(ref(id));replayEnergy()}
function render(){
  translate();
  $("levels").replaceChildren();
  for(const level of [90,95,99]){
    const b=node("button"),id="E"+level;
    b.value=level;
    b.append(node("b","",level+"%"),node("span","","Q ≥ "+pct(DATA.floors[id+"Q"])),node("span","","R ≥ "+num(DATA.floors[id+"R"])));
    b.onclick=()=>selectCase(id+current.case.at(-1));
    $("levels").append(b);
  }
  display(current);replayEnergy();
  const box=$("pairs");box.replaceChildren();
  if(!DATA.records.length)note("pairs",t("暂无社区提交。六组参考构造均不占榜。","No community results yet. The six controls are unranked."));
  for(const r of DATA.records.slice().reverse()){
    const row=node("div"),issue=node("a","","#"+r.issue+" · @"+r.user);
    issue.href=repoURL+"/issues/"+r.issue;
    row.append(node("b","",r.case),issue);
    if(r.role==="challenger"){
      const load=node("button","",t("载入挑战","Load challenge"));
      load.onclick=()=>{display(r.candidate);replayEnergy();$("levels").scrollIntoView()};
      row.append(node("span","",metric(r.case,r.value)),load);
      if(DATA.pending.includes(r.issue)){
        const b=node("button","",t("准备答辩","Prepare defense"));
        b.onclick=()=>{
          display(r.candidate);replayEnergy();
          candidate({task:DATA.task,case:r.case,role:"defender",issue:r.issue,digest:r.digest,checks:energyReplay(r.candidate).checks});
          $("candidate").closest("details").open=true;
          $("candidate").focus();
        };
        row.append(b);
      }
    }else row.append(node("span","",t("复核 #","Replay #")+r.candidate.issue+" · η ≈ "+pct(r.value)));
    box.append(row);
  }
}
$("phase").onclick=()=>selectCase(current.case.slice(0,3)+"Q");
$("raw").onclick=()=>selectCase(current.case.slice(0,3)+"R");
$("resetShape").onclick=()=>selectCase(current.case);
$("best").onclick=()=>{display(record(current.case).candidate);replayEnergy()};
$("replay").onclick=replayEnergy;
for(const id of ["carrier","width","odd"])$(id).oninput=()=>display({...current,shape:[+$("carrier").value,+$("width").value,current.case.endsWith("Q")?0:+$("odd").value]});
$("search").onclick=()=>{
  const id=current.case,level=DATA.limits[id],rand=(a,b)=>a+Math.floor(Math.random()*(b-a+1));
  let best=null,high=0;
  for(let i=0;i<256;i++){
    const d=rand({90:245,95:282,99:347}[level],470);
    const room=Math.floor(DATA.envelope_ppm[d-240]*100/level-1e6);
    if(room<1)continue;
    const x={...current,shape:[rand(18000,29000),d,id.endsWith("Q")?0:rand(1,Math.min(90000,room))]};
    const r=energyScore(x,DATA);
    if(r.energy>=level*10000&&r.value>high){best=x;high=r.value}
  }
  if(best){display(best);replayEnergy()}
  else note("notice",t("本轮无可用构造。","No valid candidate this round."),true);
};
$("local").onclick=()=>copyClaim(joinLink.href,"",t("请读取 "+joinLink.href+"，只做一轮本地搜索和验证，不得公开写入。","Read "+joinLink.href+" and run one local search and verification. No public writes."));
$("candidate").oninput=()=>{$("toAccount").hidden=true;note("feedback","")};
$("check").onclick=()=>{
  try{
    const raw=$("candidate").value,x=JSON.parse(raw);
    if(new TextEncoder().encode(raw).length>1024||(raw.match(/:/g)||[]).length!==(x.role==="challenger"?4:6))throw Error("format");
    energyCheck(x,DATA);
    display(x.role==="challenger"?x:DATA.records.find(r=>r.issue===x.issue).candidate);
    replayEnergy();candidate(x);
    note("feedback",t("验算通过。提交另需符合纪录、身份与去重要求。","Verified locally. Record, identity and duplicate checks also apply."));
  }catch{$("toAccount").hidden=true;note("feedback",t("请检查格式、能量、误差界或答辩凭证。","Check format, energy, gap or defense measurements."),true)}
};
$("toAccount").onclick=()=>{try{sessionStorage.setItem("snrq-candidate",$("candidate").value)}catch{}};
render();

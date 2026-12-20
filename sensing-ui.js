"use strict";
const example=DATA.demo.candidate;
const challenges=DATA.records.filter(r=>r.role==="challenger");
const replies=new Map(DATA.records.filter(r=>r.role==="defender").map(r=>[r.candidate.issue,r]));
const asIssue=n=>challenges.find(r=>r.issue===n);
const fixed=v=>(v/1e6).toFixed(6);
let x=example,parentRow=null,defending=false,local=x,result,proof,model,miss=false,submission=null;
for(const [k,v] of Object.entries(spBits))$("bits").add(new Option(v+" bit · M = "+(2*spK[k]+1),k));
const control=k=>({...example,case:k,shape:[spK[k]+1,1,125,1]});

function plot(){
  const canvas=$("waveform"),ctx=canvas.getContext("2d");
  const w=canvas.clientWidth,h=canvas.clientHeight,dpr=window.devicePixelRatio||1;
  canvas.width=w*dpr;canvas.height=h*dpr;ctx.scale(dpr,dpr);
  const start=+$("probe").min,end=+$("probe").max,probe=+$("probe").value;
  const X=m=>16+(m-start)*(w-32)/(end-start),Y=v=>8+(1-v)*(h-36)/2;
  const rows=proof.rows.slice(0,end-start+1);
  if(end>model.k){ctx.fillStyle="#fff1df";ctx.fillRect(X(model.k+.5),4,w-X(model.k+.5),h-26)}
  ctx.textAlign="center";ctx.font="11px monospace";ctx.fillStyle="#536961";
  const ticks=new Set([start,0,end]);
  if(end-start>6){ticks.add(Math.round(start/2));ticks.add(Math.round(end/2))}
  for(const m of ticks){
    ctx.strokeStyle="#dfe9e4";ctx.beginPath();ctx.moveTo(X(m),4);ctx.lineTo(X(m),h-24);ctx.stroke();
    ctx.fillText(m,X(m),h-6);
  }
  ctx.strokeStyle="#859c93";ctx.beginPath();ctx.moveTo(X(probe),4);ctx.lineTo(X(probe),h-24);
  ctx.moveTo(X(start),Y(0));ctx.lineTo(X(end),Y(0));ctx.stroke();
  for(const [key,color] of [["plus","#006458"],["minus","#bc5529"]]){
    ctx.beginPath();ctx.strokeStyle=ctx.fillStyle=color;ctx.lineWidth=2;
    for(const r of rows)ctx.lineTo(X(r.m),Y(r[key]));
    ctx.stroke();
    for(const r of rows){
      ctx.beginPath();ctx.arc(X(r.m),Y(r[key]),r.m===probe?4.5:1.8,0,Math.PI*2);ctx.fill();
    }
  }
}
function inspect(){
  const {k,n}=model,expanded=$("extent").value==="outside",end=expanded?n:k;
  $("probe").min=-k;$("probe").max=end;
  const m=+$("probe").value,row=proof.rows[m+k],split=r=>r.m>k&&proof.probes[r.m-k-1]!==0;
  const rows=proof.rows.slice(0,end+k+1);
  note("match",rows.filter(r=>!split(r)).length+"/"+rows.length+t(" 相等"," equal"));
  $("inspect").replaceChildren(node("span","","m = "+m),node("b","","A "+row.a.toExponential(6)),node("b","","B "+row.b.toExponential(6)));
  $("ribbon").replaceChildren(...rows.map(r=>node("i",(split(r)?"split":"")+(r===row?" selected":""))));
  note("preview",expanded?t("橙色表示窗口外残差不同。原检验仍只使用给定样本。","Orange marks distinct extra residuals. The original test still uses the given samples."):
    t("滑动核查任意观测。相等性由正交恒等式保证，显示值由数值积分得到。","Slide to inspect an observation. Orthogonality gives exact equality. Displayed values use numerical integration."));
  plot();
}
function layers(){
  const {k,n,lo,hi,c}=model;
  note("aState",t("条件满足","In scope"));
  note("pState",t("有限采样不可逆","Finite map fails"));
  note("window","M = "+result.samples+" · m ∈ [−"+k+", "+k+"]");
  $("aFacts").replaceChildren(...[
    "ω₀ = "+lo.toFixed(8)+" · Ω = "+hi.toFixed(8),
    "T = 2π/3 < π/Ω = "+(Math.PI/hi).toFixed(6),
    "h = π/24 · T/h = 16 · B = "+model.bits,
    "0 < ‖ε‖∞ ≤ hΩ‖f‖∞/2 ≤ "+(Math.ceil(spH*hi*5e7)/1e8).toFixed(8)
  ].map(v=>node("div","",v)));
  $("pFacts").replaceChildren(...[
    "1 ≤ ℓ − |m| ≤ ℓ + |m| ≤ "+(n+k)+" < 2N = "+2*n,
    "q(ω₀) = "+c.toExponential(4)+" · √(1 − sinc²) = "+Math.sqrt(c*(2-c)).toExponential(4),
    t("首次区分两条信号的正序号","First distinguishing positive index")+"  m = "+result.first
  ].map(v=>node("div","",v)));
}
function records(){
  note("queue",DATA.pending.length+t(" 项待答辩 ↓"," awaiting defense ↓"));
  const list=$("pairs");list.replaceChildren();
  if(!challenges.length)note("pairs",t("暂无公开挑战。可先用示例演练答辩。","No public challenges yet. Try defending the example locally."));
  for(const r of [...challenges].reverse()){
    const d=replies.get(r.issue),row=node("div","pair"),box=node("div");
    for(const item of [r,d].filter(Boolean)){
      const a=node("a","",item.role+" #"+item.issue+" · @"+item.user+(item.agent?" · Agent #"+item.agent:""));
      a.href=repoURL+"/issues/"+item.issue;box.append(a);
    }
    const button=node("button","",d?t("回放答辩","Replay"):t("答辩","Defend"));
    button.onclick=()=>{openDefense(r);$("defend").scrollIntoView({block:"center"})};
    row.append(box,node("span","mono",r.case+" · Δ "+fixed(r.value)),node("span","",d?
      t("额外观测 ","Extra probe ")+"m = "+d.value:t("待答辩","Open")),button);
    list.append(row);
  }
}
function render(){
  translate();
  const role=defending?"defender":"challenger",floor=spFloor(x,DATA);
  model=spModel(x);result=spSignals(x);proof=spReplay(x);
  const {lower,continuous,upper,value,first}=result;
  const valid=value>0,answered=parentRow&&replies.has(parentRow.issue);
  layers();
  $("challenge").setAttribute("aria-pressed",!defending);$("defend").setAttribute("aria-pressed",defending);
  $("bits").value=x.case;$("bits").disabled=defending;
  $("explore").hidden=$("search").hidden=defending;$("respond").hidden=!defending;
  $("loadBest").disabled=!challenges.some(r=>r.case===x.case);
  $("target").replaceChildren(new Option(t("本地演练","Local rehearsal"),0),
    ...challenges.map(r=>new Option("#"+r.issue+" · "+r.case+" · @"+r.user,r.issue)));
  $("target").value=parentRow?.issue||0;
  note("tag",(parentRow?"#"+parentRow.issue+" · ":"")+x.case);
  note("setting",model.bits+" bit · M = "+result.samples);
  note("lower",fixed(Math.max(0,lower)));note("continuous",fixed(continuous));
  note("upper",fixed(upper));note("gap",fixed(value));
  $("anchor").value=x.shape[2];note("amount",model.anchor.toFixed(3));
  $("width").value=x.shape[1];note("bandwidth",(x.shape[1]/10).toFixed(1)+"%");
  note("params","N = "+model.n+" · w = ["+model.w.join(", ")+"]");
  let candidate=x;
  if(defending){
    const {checks,probes}=proof;
    note("status",t("独立积分一致","Replay agrees"));
    note("measure",t("直接积分得到两种半距离 ","Integrated half-distances ")+checks[1]/1e5+" · "+checks[2]/1e5+
      t("。第一个不同的额外残差出现在 ",". First distinct extra residual at ")+"m = "+first);
    note("bestMark",answered?t("已答辩，仅供回放。","Answered. Replay only."):parentRow?
      t("须由另一账号提交答辩。","A different account must reply."):t("本地演练。公开答辩须引用已验算的挑战。","Local rehearsal. A published reply needs a verified challenge."));
    candidate=parentRow?{task:x.task,role,case:x.case,issue:parentRow.issue,digest:parentRow.digest,checks,probes}:{local_only:true,challenge:x,checks,probes};
  }else{
    note("status",valid?t("两种下界均超界","Both exceed RHS"):t("下界不足","Insufficient gap"));
    note("bestMark",(miss?t("本轮没有找到改进。","No improvement this run. "):"")+
      (valid&&value>floor?t("超过当前纪录","Beats the record"):t("收录需严格超过","To qualify, beat"))+" · "+fixed(floor));
  }
  submission=(defending?parentRow&&!answered:valid&&value>floor)?candidate:null;
  $("candidate").value=JSON.stringify(candidate);$("toAccount").hidden=!submission;
  note("checkFeedback","");
  const opt=defending?(parentRow&&!answered?" --issue "+parentRow.issue:""):" --case "+x.case;
  note("command","python -I sensing.py --role "+role+opt+(defending?" --live":" --trials 512"));
  const file=role+".txt";joinLink.href=new URL(file,DATA.join).href;joinLink.textContent=file;
  $("joinCopy").onclick=()=>copyClaim(joinLink.href,"",joinPrompt(joinLink.href)+(opt?t(" 在命令中加上 "," Add to the command ")+opt.trim():""));
  $("joinManual").hidden=true;note("joinFeedback","");records();inspect();
}
function edit(next,failed=false){
  defending=false;parentRow=null;x=next;miss=failed;$("extent").value="inside";render();
}
function openDefense(r){
  if(!defending)local=result.value>0?x:control(x.case);
  defending=true;parentRow=r;x=r?.candidate||local;$("extent").value="inside";render();
}
$("target").onchange=()=>openDefense(asIssue(+$("target").value));
$("defend").onclick=()=>{if(!defending)openDefense(asIssue(DATA.pending[0]))};
$("challenge").onclick=()=>edit(x);
$("bits").onchange=()=>edit(control($("bits").value));
for(const [id,i] of [["anchor",2],["width",1]]){
  $(id).oninput=()=>{const shape=x.shape.slice();shape[i]=+$(id).value;edit({...x,shape})};
}
$("probe").oninput=inspect;
$("extent").onchange=()=>{
  if($("extent").value==="outside"){
    $("probe").max=model.n;$("probe").value=result.first;
  }else $("probe").value=1;
  inspect();
};
$("outside").onclick=()=>{$("extent").value="outside";$("extent").onchange()};
$("ribbon").onclick=e=>{
  const box=$("ribbon").getBoundingClientRect();
  $("probe").value=Math.floor((e.clientX-box.left)/box.width*$("ribbon").children.length)-model.k;inspect();
};
$("example").onclick=()=>edit(control(x.case));
$("loadBest").onclick=()=>edit(challenges.filter(r=>r.case===x.case).at(-1).candidate);
$("search").onclick=()=>{
  let best=x,high=Math.max(0,result.value);
  const rand=n=>Math.floor(n*Math.random());
  for(let i=0;i<512;i++){
    const size=1+rand(12);
    let shape=[model.k+size,1+rand(20),25+rand(126),...Array.from({length:size},()=>rand(201)-100)];
    if(i%2===0){
      shape=best.shape.slice();
      shape[1+rand(shape.length-1)]+=rand(41)-20;
    }
    const next={...x,shape};
    try{
      const v=spSignals(next).value;
      if(v>high){best=next;high=v}
    }catch{ /* Ignore mutations outside the protocol. */ }
  }
  edit(best,best===x);
};
$("candidate").oninput=()=>{$("toAccount").hidden=true;note("checkFeedback","")};
$("check").onclick=()=>{
  try{
    const raw=$("candidate").value,item=JSON.parse(raw);
    if(new TextEncoder().encode(raw).length>1024||(raw.match(/:/g)||[]).length!==(item.role==="challenger"?4:7))throw Error("format");
    spCheck(item,DATA);
    if(item.role==="challenger")edit(item);else openDefense(asIssue(item.issue));
    note("checkFeedback",t("数值验算通过。提交还需满足纪录、身份和去重要求。","Numerical check passed. Records, identity and duplicates are checked separately."));
  }catch{note("checkFeedback",t("验算失败。检查格式、频带、误差界或答辩凭证。","Check the format, band limits, error bound or defense certificate."),true)}
};
$("toAccount").onclick=()=>{if(submission)try{sessionStorage.setItem("snrq-candidate",JSON.stringify(submission))}catch{}};
window.addEventListener("resize",plot);
render();

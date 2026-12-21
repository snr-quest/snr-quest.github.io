"use strict";
const grid=DATA.grid,rows=grid.rows,example=DATA.demo.candidate;
const pct=v=>(v/10000).toFixed(2)+"%",dist=i=>(rows[i].um/1e6).toFixed(4);
const span=r=>r.count?dist(r.first)+"–"+dist(r.last)+" m":"—";
let x={...example},chart=null,miss=false;
for(const [k,v] of Object.entries(airyLimits))$("threshold").add(new Option(v/10000+"%",k));
const inputs=example.amps.map((_,i)=>{
  const label=node("label","","G"+(i+1)),select=node("select");
  for(let j=1;j<=16;j++)select.add(new Option(j,j));
  label.append(select);$("amps").append(label);
  select.onchange=()=>{
    const a=inputs.map(f=>+f.value),gcd=a.reduce(airyGcd);
    x={...x,amps:a.map(v=>v/gcd)};
    miss=false;render(false);
  };
  return select;
});
function plot(){
  if(!chart)return;
  const c=$("contrast"),w=c.clientWidth,h=c.clientHeight,r=devicePixelRatio||1;
  if(!w||!h)return;
  c.width=w*r;c.height=h*r;
  const ctx=c.getContext("2d");ctx.scale(r,r);
  const {values,compare,run}=chart;
  const X=i=>39+(w-59)*i/90,Y=v=>12+(1-v/1e6)*(h-42);
  ctx.fillStyle="#e7f5da";
  if(run.count)ctx.fillRect(X(run.first-.5),12,X(run.last+.5)-X(run.first-.5),h-42);
  ctx.font="11px monospace";ctx.fillStyle="#506962";ctx.textAlign="right";
  for(let v=0;v<=100;v+=20){
    ctx.fillText(v+"%",32,Y(v*10000)+4);
    ctx.strokeStyle="#d8e3db";ctx.beginPath();ctx.moveTo(X(0),Y(v*10000));ctx.lineTo(X(90),Y(v*10000));ctx.stroke();
  }
  ctx.textAlign="center";
  for(let i=0;i<=90;i+=w<420?30:15)ctx.fillText((rows[i].um/1e6).toFixed(2),X(i),h-9);
  ctx.setLineDash([5,4]);ctx.strokeStyle="#193934";ctx.lineWidth=1.4;
  const level=Y(airyLimits[x.case]);
  ctx.beginPath();ctx.moveTo(X(0),level);ctx.lineTo(X(90),level);ctx.stroke();
  const index=+$("probe").value;
  ctx.strokeStyle="#91a29b";ctx.beginPath();ctx.moveTo(X(index),12);ctx.lineTo(X(index),h-30);ctx.stroke();
  for(const [a,color,dash] of [[compare,"#c15122",[]],[values,"#006458",[]]]){
    if(!a)continue;
    ctx.strokeStyle=ctx.fillStyle=color;ctx.lineWidth=2.1;ctx.setLineDash(dash);
    ctx.beginPath();a.forEach((v,i)=>ctx.lineTo(X(i),Y(v)));ctx.stroke();
    ctx.beginPath();ctx.arc(X(index),Y(a[index]),3.7,0,2*Math.PI);ctx.fill();
  }
  $("readout").replaceChildren(node("span","",dist(index)+" m"),node("b","",pct(values[index])),
    node("span","",pct(compare[index])),node("span","",rows[index].masks[2].visible+"/128 "+t("可见","visible")));
}
function render(sync=true){
  translate();
  const tgt=airyLimits[x.case],floor=airyFloor(x,DATA);
  const values=airyProfile(x.amps,grid),run=airyBest(values,tgt,grid),valid=run.count>=5;
  const canPost=valid&&airyBetter(run,floor);
  chart={values,compare:rows.map(r=>r[$("family").value]),run};
  $("threshold").value=x.case;
  $("best").disabled=!floor.candidate;
  if(sync)inputs.forEach((el,i)=>el.value=x.amps[i]);
  const loaded=DATA.records.find(r=>r.candidate===x);
  note("referenceLabel",$("family").selectedOptions[0].textContent);
  note("sourceTag",loaded?"#"+loaded.issue:"10 GHz · 30°");
  note("selection",span(run));note("limit",tgt/10000+"%");
  note("airMetric",t("最长连续达标点数","Longest qualifying run"));
  note("gap",run.count+" / 91");
  note("outcome",valid?t("最弱点仍达 ","Minimum ")+pct(run.value)+t("，任何波束最多再提升 "," · Any beam can gain at most ")+
    (10*Math.log10(1e6/run.value)).toFixed(3)+" dB":t("至少需要连续 5 个达标点。","At least five consecutive samples required."));
  note("bestMark",miss?t("本轮没有找到改进，可调整权重再试。","No improvement in this run. Try a new taper."):
    (canPost?t("超过当前纪录","New local record"):t("需超过当前纪录","Beat the current record"))+" · "+floor.count+t(" 点，最低 "," samples, min ")+pct(floor.value));
  note("numbers",t("统一化简后的幅度 ","Reduced amplitudes ")+x.amps.join(", ")+
    (valid?" · "+t("NFD 行号 ","NFD indices ")+(rows[run.first].index+1)+"–"+(rows[run.last].index+1):""));
  $("candidate").value=JSON.stringify(x);$("toAccount").hidden=!canPost;
  const opt="--case "+x.case;
  note("command","python -I airy.py "+opt);
  const file="airy-challenger.txt";
  joinLink.href=new URL(file,DATA.join).href;joinLink.textContent=file;
  $("joinCopy").onclick=()=>copyClaim(joinLink.href,"",joinPrompt(joinLink.href)+t(" 在命令中加上 "," Add to the command ")+opt);
  $("joinManual").hidden=true;note("joinFeedback","");
  showChallenges(r=>span(r)+" · "+r.count+t(" 点"," samples")+" · "+pct(r.value),
    r=>{x=r.candidate;miss=false;render()});
  plot();
}
$("family").onchange=()=>render(false);
$("threshold").onchange=()=>{x={...x,case:$("threshold").value};miss=false;render()};
$("probe").oninput=plot;
$("contrast").onclick=e=>{
  $("probe").value=Math.round(90*(e.offsetX-39)/($("contrast").clientWidth-59));plot();
};
$("replay").onclick=()=>{x={...example,case:x.case};miss=false;render()};
$("best").onclick=()=>{x=airyFloor(x,DATA).candidate;miss=false;render()};
$("search").onclick=()=>{
  let best=chart.run,a=x.amps.map(v=>v*Math.max(1,Math.floor(12/Math.max(...x.amps))));
  for(let i=0;i<128;i++){
    const b=[...a];b[Math.floor(Math.random()*8)]=1+Math.floor(Math.random()*16);
    const r=airyBest(airyProfile(b,grid),airyLimits[x.case],grid);
    if(airyBetter(r,best)||r.count===best.count&&r.value===best.value){a=b;best=r}
  }
  const g=a.reduce(airyGcd);x={...x,amps:a.map(v=>v/g)};
  miss=!airyBetter(best,airyFloor(x,DATA));render();
};
$("toAccount").onclick=()=>{try{sessionStorage.setItem("snrq-candidate",$("candidate").value)}catch{}};
window.addEventListener("resize",plot);
render();

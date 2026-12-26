"use strict";
const grid=DATA.grid,rows=grid.rows,example=DATA.demo.candidate;
const pct=v=>(v/10000).toFixed(2)+"%",dist=i=>(rows[i].um/1e6).toFixed(4);
const span=r=>r.count?dist(r.first)+"–"+dist(r.last)+" m":"—";
function leader(key){
  const floor=airyFloor({case:key},DATA);
  return floor.candidate||{...example,case:key,amps:floor.amps||example.amps};
}
const uniform=airyEnvelope(airyMasks(example.amps,grid));
let x=leader(DATA.default_case),chart=null,miss=false;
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
  const {values,compare,run,masks}=chart;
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
  const at=masks.map(v=>v[index]),worst=at.indexOf(Math.min(...at));
  $("maskValues").replaceChildren(...at.map((v,i)=>{
    const offset=grid.offset_mm[i];
    const cell=node("span",v===at[worst]?"weak":"",(offset>0?"+":"")+offset+" mm");
    cell.append(node("b","",pct(v)));
    return cell;
  }));
  $("readout").replaceChildren(node("span","",dist(index)+" m"),node("b","",pct(values[index])),
    node("span","",pct(compare[index])),node("span","",rows[index].masks[x.case.startsWith("R")?worst:2].visible+"/128 "+t("可见","visible")));
}
function render(sync=true){
  translate();
  const tgt=airyLimits[x.case],floor=airyFloor(x,DATA);
  const robust=x.case.startsWith("R"),suffix=x.case.slice(1);
  const masks=airyMasks(x.amps,grid),envelope=airyEnvelope(masks);
  const values=robust?envelope:masks[2],run=airyBest(values,tgt,grid),valid=run.count>=5;
  const canPost=valid&&airyBetter(run,floor);
  const common=airyBest(envelope,tgt,grid),nominal=airyBest(masks[2],tgt,grid);
  const rBase=DATA.controls["R"+suffix],hBase=DATA.controls["H"+suffix];
  chart={values,compare:robust?uniform:rows.map(r=>r[$("family").value]),run,masks};
  $("robust").setAttribute("aria-pressed",String(robust));
  $("nominal").setAttribute("aria-pressed",String(!robust));
  $("familyChoice").hidden=robust;
  $("worstNote").hidden=$("maskValues").hidden=!robust;
  $("threshold").replaceChildren(...Object.entries(airyLimits).filter(([k])=>k[0]===x.case[0]).map(([k,v])=>new Option(k+" · "+v/10000+"%",k)));
  $("threshold").value=x.case;
  $("best").disabled=!floor.candidate&&!floor.issue;
  if(sync)inputs.forEach((el,i)=>el.value=x.amps[i]);
  const loaded=DATA.records.find(r=>r.candidate===x)||
    Object.entries(DATA.archive).map(([issue,c])=>({issue,candidate:c})).find(r=>r.candidate.amps.join()===x.amps.join());
  note("designLabel",robust?t("当前方案 · 最低效率","Design · worst"):t("当前方案","Design"));
  note("referenceLabel",robust?t("等权 · 最低效率","Uniform · worst"):$("family").selectedOptions[0].textContent);
  note("compareTag",tgt/10000+"%");
  const table=$("counts");table.replaceChildren();
  for(const [name,n,c] of [[t("连续点数","Run length"),t("标称","Nominal"),t("五档共同","All five")],
    [t("当前方案","Design"),nominal.count,common.count],[t("等权基线","Uniform"),hBase.count,rBase.count]]){
    const mark=typeof c==="number"?"b":"span";
    table.append(node("span","",name),node(robust?"span":mark,"",String(n)),node(robust?mark:"span","",String(c)));
  }
  const delta=run.count-DATA.controls[x.case].count;
  note("baselineDelta",t("比等权基线 ","vs uniform ")+(delta>0?"+":"")+delta+t(" 点"," samples"));
  note("sameWindow",common.count?
    t("在当前方案的五档共同区间内，等权基线最低效率为 ","On the design’s common interval, the uniform minimum is ")+
    pct(Math.min(...uniform.slice(common.first,common.last+1)))+t("，当前方案为 "," vs ")+pct(common.value):
    t("当前方案没有五档共同达标的采样点。","No target clears all five offsets with these weights."));
  note("sourceTag",loaded?"#"+loaded.issue:"10 GHz · 30°");
  note("selection",span(run));note("limit",tgt/10000+"%");
  note("airMetric",robust?t("五档共同连续达标点数","Longest run across all five offsets"):t("标称连续达标点数","Longest nominal run"));
  note("gap",run.count+" / 91");
  note("outcome",valid?t("最弱点仍达 ","Minimum ")+pct(run.value)+t("，任何波束最多再提升 "," · Any beam can gain at most ")+
    (10*Math.log10(1e6/run.value)).toFixed(3)+" dB":t("至少需要连续 5 个达标点。","At least five consecutive samples required."));
  const badge=floor.issue?(floor.candidate?"#":t("历史复算 #","Replay #"))+floor.issue+" · ":"";
  const target=floor.count?badge+floor.count+t(" 点，最低 "," samples, min ")+pct(floor.value):
    t("尚无达标方案，至少连续五点","No qualifying design yet. Cover at least five points");
  note("bestMark",(canPost?t("超过当前基准","Beats benchmark"):miss?t("本轮未超过基准","No improvement"):t("验收基准","Benchmark"))+" · "+target);
  note("numbers",t("统一化简后的幅度 ","Reduced amplitudes ")+x.amps.join(", ")+
    (valid?" · "+t("NFD 行号 ","NFD indices ")+(rows[run.first].index+1)+"–"+(rows[run.last].index+1):""));
  $("candidate").value=JSON.stringify(x);$("toAccount").hidden=!canPost;
  const opt="--case "+x.case;
  note("command","python -I airy.py "+opt+" --trials 256");
  const file="airy-challenger.txt";
  joinLink.href=new URL(file,DATA.join).href;joinLink.textContent=file;
  $("joinCopy").onclick=()=>copyClaim(joinLink.href,"",joinPrompt(joinLink.href)+t(" 在命令中加上 "," Add to the command ")+opt);
  $("joinManual").hidden=true;note("joinFeedback","");
  showChallenges(r=>{
    const m=DATA.comparisons[r.issue];
    return span(r)+" · "+pct(r.value)+" · "+t("标称 ","Nominal ")+m.nominal.count+t(" / 五档 "," / all five ")+m.common.count;
  },
    r=>{x=r.candidate;miss=false;render()});
  plot();
}
function mode(prefix){
  x={...x,case:prefix+x.case.slice(1)};miss=false;render();
}
$("robust").onclick=()=>mode("R");
$("nominal").onclick=()=>mode("H");
$("family").onchange=()=>render(false);
$("threshold").onchange=()=>{x={...x,case:$("threshold").value};miss=false;render()};
$("probe").oninput=plot;
$("contrast").onclick=e=>{
  $("probe").value=Math.max(0,Math.min(90,Math.round(90*(e.offsetX-39)/($("contrast").clientWidth-59))));plot();
};
$("replay").onclick=()=>{x={...example,case:x.case};miss=false;render()};
$("best").onclick=()=>{x=leader(x.case);miss=false;render()};
$("search").onclick=()=>{
  let best=airySearchScore(x.amps,grid,x.case),a=x.amps.map(v=>v*Math.max(1,Math.floor(12/Math.max(...x.amps))));
  for(let i=0;i<128;i++){
    const b=[...a];b[Math.floor(Math.random()*8)]=1+Math.floor(Math.random()*16);
    const r=airySearchScore(b,grid,x.case);
    if(airyBetter(r,best)||r.count===best.count&&r.value===best.value){a=b;best=r}
  }
  const g=a.reduce(airyGcd);x={...x,amps:a.map(v=>v/g)};
  miss=best.count<5||!airyBetter(best,airyFloor(x,DATA));render();
};
$("toAccount").onclick=()=>{try{sessionStorage.setItem("snrq-candidate",$("candidate").value)}catch{}};
window.addEventListener("resize",plot);
render();

"use strict";
const grid=DATA.grid,rows=grid.rows,example=DATA.demo.candidate;
const challenges=DATA.records.filter(r=>r.role==="challenger");
const replies=new Map(DATA.records.filter(r=>r.role==="defender").map(r=>[r.candidate.issue,r]));
const asIssue=n=>challenges.find(r=>r.issue===n);
const pct=v=>(v/10000).toFixed(2)+"%",dist=i=>(rows[i].um/1e6).toFixed(4);
const span=r=>r.count?dist(r.first)+"–"+dist(r.last)+" m":"—";
let x={...example},parentRow=null,defending=false,local=x,chart=null,miss=false;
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
  const {values,compare,shifted,run}=chart;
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
  for(const [a,color,dash] of [[compare,"#c15122",[]],[values,"#006458",[]],[shifted,"#6756b2",[4,3]]]){
    if(!a)continue;
    ctx.strokeStyle=ctx.fillStyle=color;ctx.lineWidth=2.1;ctx.setLineDash(dash);
    ctx.beginPath();a.forEach((v,i)=>ctx.lineTo(X(i),Y(v)));ctx.stroke();
    ctx.beginPath();ctx.arc(X(index),Y(a[index]),3.7,0,2*Math.PI);ctx.fill();
  }
  $("readout").replaceChildren(node("span","",dist(index)+" m"),node("b","",pct(values[index])),
    node("span","",pct(compare[index])),node("span","",shifted?pct(shifted[index]):rows[index].masks[2].visible+"/128 "+t("可见","visible")));
}
function records(){
  note("queue",DATA.pending.length+t(" 项待答辩 ↓"," awaiting defense ↓"));
  const list=$("pairs");list.replaceChildren();
  if(!challenges.length)note("pairs",t("暂无公开挑战。等权基准仅供复算。","No public challenges yet. Uniform weights are a local control."));
  for(const r of [...challenges].reverse()){
    const d=replies.get(r.issue),row=node("div","pair"),box=node("div");
    for(const item of [r,d].filter(Boolean)){
      const a=node("a","",item.role+" #"+item.issue+" · @"+item.user+(item.agent?" · Agent #"+item.agent:""));
      a.href=repoURL+"/issues/"+item.issue;box.append(a);
    }
    const button=node("button","",d?t("回放答辩","Replay"):t("答辩","Defend"));
    button.onclick=()=>{openDefense(r);$("defend").scrollIntoView({block:"center"})};
    row.append(box,node("span","mono",r.case+" · "+span(r)),node("span","",d?
      r.count+" → "+d.count+t(" 点"," samples"):r.count+t(" 点 · 待答辩"," samples · Open")),button);
    list.append(row);
  }
}
function render(sync=true){
  translate();
  const role=defending?"defender":"challenger",tgt=airyLimits[x.case],floor=airyFloor(x,DATA);
  const values=airyProfile(x.amps,grid),run=airyBest(values,tgt,grid),valid=run.count>=5;
  const s=defending?airyStress(x,grid):null,shifted=s?airyProfile(x.amps,grid,s.shift):null;
  const answered=parentRow&&replies.has(parentRow.issue);
  const canPost=defending?!!parentRow&&!answered:valid&&airyBetter(run,floor);
  chart={values,compare:rows.map(r=>r[$("family").value]),shifted,run};
  $("challenge").setAttribute("aria-pressed",!defending);$("defend").setAttribute("aria-pressed",defending);
  $("defend").disabled=!defending&&!valid&&!DATA.pending.length;
  $("threshold").value=x.case;$("threshold").disabled=defending;
  $("editor").hidden=defending;$("adjusted").hidden=$("defenseControls").hidden=!defending;
  $("best").disabled=!floor.candidate;
  if(sync)inputs.forEach((el,i)=>el.value=x.amps[i]);
  $("target").replaceChildren(new Option(t("本地演练","Local rehearsal"),0),
    ...challenges.map(r=>new Option("#"+r.issue+" · "+r.case+" · @"+r.user,r.issue)));
  $("target").value=parentRow?.issue||0;
  note("referenceLabel",$("family").selectedOptions[0].textContent);
  note("sourceTag",parentRow?"#"+parentRow.issue:"10 GHz · 30°");
  note("selection",span(run));note("limit",tgt/10000+"%");
  note("airMetric",s?t("最不利偏移下最长达标段","Longest run under worst offset"):t("最长连续达标点数","Longest qualifying run"));
  note("gap",s?s.count+" / "+run.count:run.count+" / 91");
  let candidate=x;
  if(s){
    note("outcome",t("最不利横向误差 ","Worst lateral error ")+s.shift+" mm · "+t("最低 ","Min ")+pct(s.value));
    note("stressText",t("固定幅度 ","Frozen weights ")+x.amps.join(" · ")+t("。在原区间内枚举 −40、−20、0、20、40 mm 的遮挡位置估计误差。"," · Test −40, −20, 0, 20 and 40 mm within the original run."));
    note("bestMark",answered?t("已答辩，仅供回放。","Answered. Replay only."):parentRow?t("挑战者本人不能答辩。","A different account must reply."):t("本地演练。公开答辩须引用已验算的挑战。","Local rehearsal. A published reply needs a verified parent."));
    candidate=parentRow?{task:x.task,role,case:x.case,issue:parentRow.issue,digest:parentRow.digest,shift:s.shift,corrected:s.corrected}:{local_only:true,challenge:x,stress:s};
  }else{
    note("outcome",valid?t("最弱点仍达 ","Minimum ")+pct(run.value)+t("，任何波束最多再提升 "," · Any beam can gain at most ")+
      (10*Math.log10(1e6/run.value)).toFixed(3)+" dB":t("至少需要连续 5 个达标点。","At least five consecutive samples required."));
    note("bestMark",miss?t("本轮没有找到改进，可调整权重再试。","No improvement in this run. Try a new taper."):
      (canPost?t("超过当前纪录","New local record"):t("需超过当前纪录","Beat the current record"))+" · "+floor.count+t(" 点，最低 "," samples, min ")+pct(floor.value));
  }
  note("numbers",t("统一化简后的幅度 ","Reduced amplitudes ")+x.amps.join(", ")+
    (valid?" · "+t("NFD 行号 ","NFD indices ")+(rows[run.first].index+1)+"–"+(rows[run.last].index+1):""));
  $("candidate").value=JSON.stringify(candidate);$("toAccount").hidden=!canPost;
  const opt=defending?(parentRow&&!answered?" --issue "+parentRow.issue:""):" --case "+x.case;
  note("command","python -I airy.py --role "+role+opt+(defending?" --live":""));
  const file="airy-"+role+".txt";joinLink.href=new URL(file,DATA.join).href;joinLink.textContent=file;
  $("joinCopy").onclick=()=>copyClaim(joinLink.href,"",joinPrompt(joinLink.href)+(opt?t(" 在搜索命令中加上 "," Add to the search command ")+opt.trim():""));
  $("joinManual").hidden=true;note("joinFeedback","");
  records();plot();
}
function openDefense(r){
  if(!defending)local=chart.run.count>=5?x:example;
  defending=true;parentRow=r;x=r?.candidate||local;render();
}
$("target").onchange=()=>openDefense(asIssue(+$("target").value));
$("defend").onclick=()=>{if(!defending)openDefense(asIssue(DATA.pending[0]))};
$("challenge").onclick=()=>{defending=false;parentRow=null;miss=false;render()};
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

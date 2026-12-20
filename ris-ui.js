"use strict";
const grid=DATA.slice.GHz,example=DATA.demo.candidate;
const challenges=DATA.records.filter(r=>r.role==="challenger");
const replies=new Map(DATA.records.filter(r=>r.role==="defender").map(r=>[r.candidate.issue,r]));
const db=v=>(v/1000).toFixed(3),range=x=>x.start+"–"+x.end+" GHz";
const asIssue=n=>challenges.find(r=>r.issue===n);
let current={...example},defending=false,parent=null,local={...example},miss=false;
function choices(id,values,format){
  $(id).replaceChildren(...values.map(x=>new Option(format(x),x)));
}
choices("threshold",Object.keys(risLimits),k=>risLimits[k]/1000);
for(const id of ["from","to"])choices(id,id==="from"?grid.slice(0,-2):grid.slice(2),String);
for(const id of ["left","right"])choices(id,Array.from({length:31},(_,i)=>i-(id==="left"?360:270)),v=>(v/10).toFixed(1));
function plot(){
  const c=$("contrast"),w=c.clientWidth,h=c.clientHeight,r=devicePixelRatio||1;
  if(!w||!h)return;
  c.width=w*r;c.height=h*r;
  const ctx=c.getContext("2d");ctx.scale(r,r);
  const x=current,t=risLimits[x.case],a=grid.indexOf(x.start),b=grid.indexOf(x.end);
  const series=[[risCurve(DATA.slice.sim,x.left,x.right),"#006458"],[risCurve(DATA.slice.meas,x.left,x.right),"#c15122"]];
  if(defending){
    const k=risStress(x,DATA.slice).shift;
    series.push([risCurve(DATA.slice.meas,x.left,x.right,k).map(v=>v+1000),"#6756b2"]);
  }
  const values=series.flatMap(([v])=>v);
  const top=5000*Math.ceil((Math.max(t,...values)+500)/5000),bottom=5000*Math.floor((Math.min(0,...values)-100)/5000);
  const X=i=>34+(w-53)*i/24,Y=v=>14+(top-v)*(h-46)/(top-bottom);
  ctx.fillStyle="#e8f6d9";ctx.fillRect(X(a-.45),14,X(b+.45)-X(a-.45),h-46);
  ctx.font="12px "+getComputedStyle(document.body).getPropertyValue("--mono");
  ctx.fillStyle="#506962";ctx.textAlign="right";
  for(let v=bottom;v<=top;v+=5000){
    ctx.fillText(v/1000,25,Y(v)+4);
    ctx.strokeStyle="#d8e3db";ctx.beginPath();ctx.moveTo(X(0),Y(v));ctx.lineTo(X(24),Y(v));ctx.stroke();
  }
  ctx.textAlign="center";
  for(let i=0;i<25;i+=w<420?6:4)ctx.fillText(grid[i],X(i),h-10);
  ctx.setLineDash([5,4]);ctx.strokeStyle="#173e35";ctx.lineWidth=1.4;
  ctx.beginPath();ctx.moveTo(X(0),Y(t));ctx.lineTo(X(24),Y(t));ctx.stroke();
  ctx.setLineDash([]);
  series.forEach(([v,color],j)=>{
    ctx.strokeStyle=color;ctx.fillStyle=color;ctx.lineWidth=2.2;
    if(j===2)ctx.setLineDash([3,3]);
    ctx.beginPath();v.forEach((n,i)=>ctx.lineTo(X(i),Y(n)));ctx.stroke();
    v.forEach((n,i)=>{ctx.beginPath();ctx.arc(X(i),Y(n),i>=a&&i<=b?3.5:1.9,0,2*Math.PI);ctx.fill()});
  });
}
function verdict(s){
  return s.state==="cleared"?t("全部达标","All pass"):s.state==="narrowed"?t("部分达标","Some pass"):t("全部仍未达标","All still fail");
}
function records(){
  note("queue",DATA.pending.length+t(" 项待答辩 ↓"," awaiting defense ↓"));
  const list=$("pairs");list.replaceChildren();
  if(!challenges.length)note("pairs",t("暂无公开挑战。上方示例仅供复算，欢迎提交新的频段。","No public challenge yet. Try the example locally or submit a new band."));
  for(const r of [...challenges].reverse()){
    const d=replies.get(r.issue),row=node("div","pair");
    const box=node("div");
    for(const item of [r,d].filter(Boolean)){
      const a=node("a","",item.role+" #"+item.issue+" · @"+item.user+(item.agent?" · Agent #"+item.agent:""));
      a.href=repoURL+"/issues/"+item.issue;box.append(a);
    }
    const button=node("button","",d?t("回放答辩","Replay"):t("答辩","Defend"));
    button.onclick=()=>{openDefense(r);$("defend").scrollIntoView({block:"center"})};
    row.append(box,node("span","mono",r.case+" · "+range(r.candidate)+" · "+db(r.value)+" dB"),
      node("span","",d?verdict(d):t("待答辩","Open")),button);
    list.append(row);
  }
}
function render(){
  translate();
  const x=current,r=risBand(x,DATA.slice),s=defending?risStress(x,DATA.slice):null;
  const role=defending?"defender":"challenger",tested=!!parent&&replies.has(parent.issue);
  const canPost=defending?!!parent&&!tested:r.value>0&&risImproves(x,r,DATA);
  $("challenge").setAttribute("aria-pressed",!defending);$("defend").setAttribute("aria-pressed",defending);
  for(const id of ["controls","findActions","strategy"])$(id).hidden=defending;
  $("defenseControls").hidden=$("adjusted").hidden=!defending;
  for(const [id,val] of Object.entries({from:x.start,to:x.end,threshold:x.case,left:x.left,right:x.right}))$(id).value=val;
  choices("target",[0,...challenges.map(r=>r.issue)],n=>n?"#"+n+" · "+range(asIssue(n).candidate)+" · @"+asIssue(n).user:t("本地演练","Local rehearsal"));
  $("target").value=parent?.issue||0;
  const demo=["case","start","end","left","right"].every(k=>example[k]===x[k]);
  note("sourceTag",parent?"#"+parent.issue:demo?t("示例 · 不收录","Example · Local"):x.case+" · "+t("本地","Local"));
  note("rule",t("虚线","Dashed")+" · "+risLimits[x.case]/1000+" dB");
  note("strategy",!DATA.available.includes(x.case)?t("当前门槛已穷举，暂无可收录的新结果。","This limit has no remaining improvements on the frozen grid."):miss?t("本次未找到新结果。试试其他门槛或角区。","No improvement in this run. Try another limit or sector."):
    t("选定门槛后，可手动调整频段和镜像角窗，或随机搜索。门槛两侧都要有正余量。","Set a limit and adjust the band and mirror window, or run a random search. Both margins must be positive."));
  note("selection",range(x));note("limit",risLimits[x.case]/1000+" dB");
  let candidate=x;
  if(s){
    note("risMetric",t("压力测试后仍未达标的点数","Samples still below the limit"));
    note("gap",(s.count-s.rescued)+" / "+s.count);
    note("outcome",verdict(s)+" · "+t("最低峰值差 ","Minimum ")+db(s.value)+" dB");
    note("bestMark",tested?t("已答辩，只读回放。","Already answered. Replay only."):parent?t("请用不同于挑战者的 GitHub 账号提交。","Submit from a different account than the challenger."):t("本地演练。公开答辩需要引用一条已验算的挑战。","Local rehearsal. A public defense requires a verified challenge."));
    note("stressText",t("固定镜像角窗 ","Fixed mirror sector ")+(x.left/10)+"° … "+(x.right/10)+"° · "+
      t("扫描 21 个偏移后，最有利的统一偏移为 ","Best of 21 common shifts ")+(s.shift/10).toFixed(1)+"° · +1 dB");
    candidate=parent?{task:x.task,role,case:x.case,issue:parent.issue,digest:parent.digest,shift:s.shift,corrected:s.corrected}:{local_only:true,challenge:x,stress:s};
  }else{
    note("risMetric",t("所有采样点的最小双侧余量","Smallest margin on either side"));
    note("gap",db(r.value)+" dB");
    const passes=r.sim.filter((v,i)=>v>risLimits[x.case]&&r.meas[i]<risLimits[x.case]).length;
    note("outcome",passes+" / "+r.count+t(" 点仿真达标、实测未达标"," samples pass only in simulation"));
    note("bestMark",canPost?t("达到当前收录标准。提交后由 GitHub Actions 复算。","Eligible on this snapshot. Actions will recheck."):
      r.value<=0?t("每一点都需满足仿真 > 门槛 > 实测。","Each point needs simulation > limit > measurement."):
      t("示例及其子段不收录。请改进采样点数或最小余量。","Example and subsets excluded. Improve sample count or margin."));
  }
  $("toAccount").hidden=!canPost;$("candidate").value=JSON.stringify(candidate);
  const header=node("tr");$("head").replaceChildren(header);
  for(const v of ["GHz",t("仿真","Sim"),t("实测","Meas"),...(s?[t("调整后","Adjusted")]:[])])header.append(node("th","",v));
  $("rows").replaceChildren(...r.sim.map((v,i)=>{
    const tr=node("tr");
    for(const z of [x.start+i*2,db(v),db(r.meas[i]),...(s?[db(s.corrected[i])]:[])])tr.append(node("td","",z));
    return tr;
  }));
  const opt=defending?(parent&&!tested?" --issue "+parent.issue:""):" --case "+x.case;
  note("command","python -I mirror.py --role "+role+opt+(defending?" --live":""));
  joinLink.href=new URL(role+".txt",DATA.join).href;joinLink.textContent=role+".txt";
  $("joinCopy").onclick=()=>copyClaim(joinLink.href,"",joinPrompt(joinLink.href)+(opt?t(" 在搜索命令中加上 "," Add to the search command ")+opt.trim():""));
  $("joinManual").hidden=true;note("joinFeedback","");
  records();plot();
}
function openDefense(target){
  if(!defending)local=risBand(current,DATA.slice).value>0?{...current}:{...example};
  defending=true;parent=target;current={...(parent?.candidate||local)};render();
}
$("challenge").onclick=()=>{defending=false;parent=null;miss=false;render()};
$("defend").onclick=()=>{if(!defending)openDefense(asIssue(DATA.pending[0]))};
$("target").onchange=()=>openDefense(asIssue(+$("target").value));
$("replay").onclick=()=>{current={...example};miss=false;render()};
$("controls").onchange=e=>{
  let start=+$("from").value,end=+$("to").value;
  if(end-start<4){
    if(e.target.id==="from")end=start+4;else start=end-4;
  }
  current={...current,start,end,case:$("threshold").value,left:+$("left").value,right:+$("right").value};
  miss=false;render();
};
$("search").onclick=()=>{
  let best=null;
  const t=risLimits[current.case],choices=Array.from({length:961},(_,i)=>i);
  for(let k=0;k<32;k++){
    const [index]=choices.splice(Math.floor(Math.random()*choices.length),1);
    const left=Math.floor(index/31)-360,right=index%31-270;
    const m=risCurve(DATA.slice.meas,left,right),g=risCurve(DATA.slice.sim,left,right).map((v,i)=>Math.min(v-t,t-m[i]));
    for(let i=0;i<25;i++){
      let value=g[i];
      for(let j=i;j<25&&g[j]>0;j++){
        value=Math.min(value,g[j]);
        const count=j-i+1;
        if(count<3||best&&(count<best.count||count===best.count&&value<=best.value))continue;
        const x={...current,start:grid[i],end:grid[j],left,right};
        if(risImproves(x,{count,value},DATA))best={x,count,value};
      }
    }
  }
  miss=!best;if(best)current=best.x;render();
};
$("toAccount").onclick=()=>{try{sessionStorage.setItem("snrq-candidate",$("candidate").value)}catch{}};
window.addEventListener("resize",plot);
render();

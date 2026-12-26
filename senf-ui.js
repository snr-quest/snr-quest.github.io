"use strict";
const angle=i=>(i-210)*900/3142, db=n=>(n/1000).toFixed(3)+" dB";
const queryCase=new URLSearchParams(location.search).get("case");
let focusRow=DATA.cases.find(r=>r.id===queryCase)||DATA.cases.at(-1);
let display,mode,zoom=false,left=0,right=420;
const graph=$("pattern"),sample=$("sample");
function plot(){
  const w=graph.clientWidth,h=graph.clientHeight,ctx=graph.getContext("2d");
  if(!display||!w)return;
  const scale=window.devicePixelRatio||1;
  graph.width=w*scale;graph.height=h*scale;ctx.scale(scale,scale);
  const mark=display.peak,close=zoom&&mark!==null;
  left=close?Math.max(0,mark-14):0;right=close?Math.min(420,mark+14):420;
  sample.min=left;sample.max=right;
  const pos=Number(sample.value),x=i=>36+(w-51)*(i-left)/(right-left),y=d=>18-(h-48)*d/50;
  ctx.font="11px monospace";ctx.textAlign="right";
  if(mark!==null){
    ctx.fillStyle="#e1f2c6";ctx.fillRect(x(mark-1.5),y(0),x(mark+1.5)-x(mark-1.5),y(-50)-y(0));
  }
  for(let v=0;v>=-50;v-=10){
    ctx.strokeStyle="#dce6df";ctx.beginPath();ctx.moveTo(36,y(v));ctx.lineTo(w-15,y(v));ctx.stroke();
    ctx.fillStyle="#526865";ctx.fillText(v===0?"0 dB":String(v),31,y(v)+4);
  }
  ctx.textAlign="center";
  for(let j=0;j<=4;j++){
    const i=left+(right-left)*j/4;
    ctx.fillText(angle(i).toFixed(close?1:0)+"°",Math.min(w-22,x(i)),h-9);
  }
  ctx.strokeStyle="#718480";ctx.beginPath();ctx.moveTo(x(pos),y(0));ctx.lineTo(x(pos),y(-50));ctx.stroke();
  for(const [curve,color,dash] of [[display.senf,"#006458",[]],[display.scalar,"#c35622",[4,3]]]){
    ctx.strokeStyle=color;ctx.setLineDash(dash);ctx.lineWidth=1.7;ctx.beginPath();
    for(let i=left;i<=right;i++)ctx.lineTo(x(i),y(curve[i]));
    ctx.stroke();ctx.fillStyle=color;ctx.beginPath();ctx.arc(x(pos),y(curve[pos]),4,0,2*Math.PI);ctx.fill();
  }
  note("sampleAngle",angle(pos).toFixed(2)+"°");
  note("sampleH","SENF "+display.senf[pos].toFixed(2)+" dB");
  note("sampleS",t("球面波 ","Scalar ")+display.scalar[pos].toFixed(2)+" dB");
}
function show(result,label,obj){
  display=result;mode=label;zoom=false;
  sample.min=0;sample.max=420;sample.value=result.peak??focusRow.target;
  $("candidate").value=JSON.stringify(obj);
  note("localStatus","");note("joinFeedback","");$("joinManual").hidden=true;
  render();
}
function pick(row,record=true){
  focusRow=row;
  const url=new URL(location.href);url.searchParams.set("case",row.id);
  if(location.protocol!=="file:")history.replaceState(null,"",url);
  if(record&&row.best)show(row.current,"record",row.best.candidate);
  else if(record&&row.example)show(row.example,"example",row.example.candidate);
  else show(row.control,"uniform",{task:DATA.task,case:row.id,amps:Array(32).fill(1)});
}
function render(){
  translate();
  const row=focusRow,r=display;
  $("focusCases").replaceChildren();
  for(const f of DATA.cases){
    const btn=node("button","",f.id+" · "+Number(f.id.slice(1))+"°");
    btn.setAttribute("aria-pressed",String(f.id===row.id));
    btn.onclick=()=>pick(f);$("focusCases").append(btn);
  }
  note("focusTitle",row.id+" · "+row.angle.toFixed(2)+"°");
  note("scanMode",mode==="example"?t("公开示例","Worked example"):mode==="uniform"?t("等幅基准","Uniform control"):mode==="record"?t("社区最佳","Best record"):t("本地候选","Local candidate"));
  note("gap",r.main_ok&&r.peak!==null?db(r.value):"—");
  note("pointing",t("主瓣最大偏差 ","Main beam error ")+r.main_error_db.toFixed(3)+" dB"+(r.main_ok?" ✓":t(" · 未达标"," · Failed")));
  note("sideLocation",r.peak===null?t("未检出符合条件的旁瓣","No qualifying sidelobe"):t("旁瓣位置 ","Sidelobe at ")+angle(r.peak).toFixed(2)+"°");
  const fmtSec=v=>v===null||v===undefined?t("超出采样弧","Out of arc"):(v>=0?"+":"")+v.toFixed(3)+" dB";
  note("sectorDiag",r.sector_db?t("保护扇区峰差 (±0.86° / ±1.43°) ","Protected sector peak diff (±0.86° / ±1.43°) ")+fmtSec(r.sector_db["3"])+" / "+fmtSec(r.sector_db["5"]):"");
  note("bestMark",t("收录需达到 ","Required ≥ ")+db((row.best?.value??row.floor)+1)+" · "+t("社区最佳 ","Best ")+(row.best?db(row.best.value):"—"));
  $("example").hidden=!row.example;
  $("loadRecord").disabled=!row.best;
  $("jumpPeak").disabled=$("zoomPeak").disabled=r.peak===null;
  note("zoomPeak",zoom?t("全角度","Full sweep"):t("放大旁瓣","Zoom sidelobe"));
  note("scanCommand","python -I senf.py --case "+row.id+" --trials 512");
  $("joinLink").href="@SNR_SITE@"+row.prompt;note("joinLink",row.id+".txt ↗");
  const records=$("scanRecords");records.replaceChildren();
  if(!DATA.records.length)records.append(node("p","",t("还没有公开改进。等幅激励和 F45 示例仅供复现，不计为贡献。","No public improvement yet. Uniform controls and the F45 example are for reproduction only.")));
  for(const item of DATA.records.slice().reverse()){
    const line=node("div","between"),link=node("a","","#"+item.issue+" · @"+item.user);
    link.href=repoURL+"/issues/"+item.issue;
    const button=node("button","",t("查看候选","View candidate"));
    button.onclick=()=>{
      pick(DATA.cases.find(f=>f.id===item.case));
      $("candidate").value=JSON.stringify(item.candidate);$("manual").open=true;
      $("manual").scrollIntoView({block:"center"});
    };
    const sec=item.sector_db?t(" · ±3/±5 扇区 "," · ±3/±5 ")+fmtSec(item.sector_db["3"])+" / "+fmtSec(item.sector_db["5"]):"";
    line.append(link,node("b","mono",item.case+" · "+db(item.value)+sec),button);
    records.append(line);
  }
  plot();
}
$("uniform").onclick=()=>pick(focusRow,false);
$("example").onclick=()=>show(focusRow.example,"example",focusRow.example.candidate);
$("loadRecord").onclick=()=>pick(focusRow,true);
$("jumpPeak").onclick=()=>{sample.value=display.peak;plot()};
$("zoomPeak").onclick=()=>{zoom=!zoom;sample.value=display.peak;render()};
sample.oninput=plot;
graph.onpointermove=graph.onclick=e=>{
  const i=Math.round(left+(right-left)*(e.clientX-graph.getBoundingClientRect().left-36)/(graph.clientWidth-51));
  sample.value=Math.min(right,Math.max(left,i));plot();
};
window.addEventListener("resize",plot);
$("local").onclick=async()=>{
  const raw=$("candidate").value;
  try{
    if((raw.match(/:/g)||[]).length!==3||new TextEncoder().encode(raw).length>512)throw Error("format");
    const obj=JSON.parse(raw);
    const ports=await senfRead($("scanFiles").files,DATA.sha256);
    if(raw!==$("candidate").value)return;
    const result=senfCheck(obj,ports);
    pick(DATA.cases.find(x=>x.id===obj.case));
    show(result,"local",obj);
    const good=result.value>(focusRow.best?.value??focusRow.floor);
    note("localStatus",good?t("超过页面纪录，提交前会复查。","Above this snapshot. Rechecked at submission."):t("尚未超过收录门槛。","Below the record threshold."));
  }catch(e){
    note("localStatus",e.message==="senfFiles"?t("请检查 32 份 NFD 文件与哈希。","Check the 32 NFD files and hashes."):t("候选格式错误。","Invalid candidate."),true);
  }
};
$("toAccount").onclick=()=>{try{sessionStorage.setItem("snrq-candidate",$("candidate").value)}catch{}};
pick(focusRow);

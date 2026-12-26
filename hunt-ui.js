"use strict";
const query=new URLSearchParams(location.search);
if(/^[A-E]\d\d$/.test(query.get("id")))location.replace("practice.html"+location.search+location.hash);
let report=DATA,layer=+query.get("layer"),current=null,busy=false,live=null;
if(!Number.isInteger(layer)||layer<2||layer>10)layer=7;
const track=()=>report.tracks[layer-2];
const leader=()=>track().history.at(-1)||track().reference;
let mask=leader().mask;
const ppm=n=>n.toLocaleString("en-US")+" ppm";
const relLoss=x=>x&&x.loss_ppm>0&&x.loss_db!==null?(x.loss_ppm/10000).toFixed(2)+"% ("+x.loss_db.toFixed(3)+" dB)":"—";
const good=x=>x&&x.stable&&x.ppm>=DATA.min_ppm;
function controls(){
  $("layer").replaceChildren();
  for(const r of report.tracks){
    const top=r.history.at(-1)||r.reference;
    const pctText=top&&typeof top.loss_ppm==="number"?" · "+(top.loss_ppm/10000).toFixed(2)+"%":"";
    const entry=node("option","","L = "+r.layer+"   ·   "+(5/r.layer).toFixed(3)+" λ   ·   "+ppm(r.best)+pctText);
    entry.value=r.layer;$("layer").append(entry);
  }
  $("layer").value=layer;
  const holder=live?.get("L"+layer);
  note("trackLabel",(leader().user?"@"+leader().user:t("项目起点","Project baseline"))+
    " · "+(holder?"@"+holder+t(" 认领中"," claimed"):live?t("可认领","Open"):t("请在认领时确认状态","Availability checked on claim")));
  $("joinCopy").disabled=Boolean(holder);
  note("joinCopy",t("复制 L"+layer+" 搜索指令","Copy L"+layer+" search"));
}
function maskView(id,text,editable){
  const root=$(id);
  if(!root.childElementCount){
    for(let j=0;j<49;j++){
      const cell=node(editable?"button":"i","");
      if(editable){
        cell.disabled=!j;
        cell.onclick=()=>{
          if(busy)return;
          change(mask.slice(0,j)+(+mask[j]+1)%4+mask.slice(j+1));
        };
      }
      root.append(cell);
    }
  }
  Array.from(root.children).forEach((cell,j)=>{
    cell.className=text?"phase"+text[j]:"mutedCell";
    cell.title=text?(Math.floor(j/7)+1)+","+(j%7+1)+" · "+(+text[j]*90)+"°":"—";
    if(editable){
      cell.setAttribute("aria-label",cell.title);
      cell.textContent=text[j];
    }
  });
}
function compare(){
  maskView("maskGrid",mask,true);
  note("prior",ppm(track().best));
  $("models").replaceChildren();
  maskView("outputA",current?.a,false);maskView("outputB",current?.b,false);
  note("relLoss",relLoss(current));
  note("margin",current?ppm(current.ppm):"—");
  if(!current){
    note("flag",t("最优解不唯一","Ambiguous"));
    note("drift","");note("verdict",t("请换一组入射相位。","Choose another illumination."));return;
  }
  const scale=Math.max(...current.powers.flat());
  for(const [j,[x,y]] of current.powers.entries()){
    const q=report.grids[j];
    const line=node("div","modelRow");
    const bars=node("div","signalBars");
    for(const [i,p] of [x,y].entries()){
      const entry=node("div",""),bar=node("i","");
      bar.style.width=100*p/scale+"%";
      const span=node("span","");span.append(bar);
      entry.append(node("small","",i?"B":"A"),span,node("b","",p.toFixed(6)));
      bars.append(entry);
    }
    const name=q===1?t("单点","Point"):q==="G12"?t("高斯 12²","Gauss 12²"):q+" × "+q;
    line.append(node("span","",name),bars,node("b",x>y?"winA":"winB",x===y?"=":x>y?"A":"B"));
    $("models").append(line);
  }
  note("flag",good(current)?t("排序翻转","Reversal"):t("未达门槛","Below threshold"));
  note("drift",t("32² 与高斯积分的最大差异 ≤ ","32² vs Gauss drift ≤ ")+ppm(current.drift_ppm)+t(" · 上限 500 ppm"," · Limit 500 ppm"));
  const status=!good(current)?t("未通过全部数值条件。","Numerical tests failed."):
    current.ppm>track().best?t("超过当前纪录，可用 Python 复核并提交。","Beat the record. Verify with Python before posting."):
    current.ppm===track().best?t("与纪录持平，继续搜索更大的翻转幅度。","Matches the record. Look for a larger margin."):
    t("存在翻转，幅度低于纪录。","Reversal below the record.");
  note("verdict",status);
}
function change(next,message=""){
  mask=next;
  current=null;
  try{current=checkWitness(report,layer,mask)}catch(e){if(e.message!=="tie")throw e}
  $("witness").value=JSON.stringify({task:report.task,layer,mask});
  $("saveWitness").disabled=false;
  note("inputNote","");note("searchNote",message);
  compare();
}
function choose(n,input){
  layer=n;
  controls();
  change(input||leader().mask);
  note("joinFeedback","");$("joinManual").hidden=true;
  if(location.protocol!=="file:"){
    const u=new URL(location.href);u.searchParams.set("layer",layer);history.replaceState(null,"",u);
  }
}
function showLog(){
  const records=report.tracks.flatMap(r=>r.history).sort((a,b)=>b.issue-a.issue);
  $("log").replaceChildren();
  if(!records.length)$("log").append(node("p","",t("等待首个超过项目起点的公开结果。","Awaiting the first public improvement.")));
  for(const record of records){
    const row=node("div",""),btn=node("button","", "L"+record.layer+" · "+relLoss(record)+" · "+ppm(record.ppm)+" · @"+record.user);
    btn.onclick=()=>{if(!busy){choose(record.layer,record.mask);$("lab").scrollIntoView()}};
    const link=node("a","","#"+record.issue+" ↗");
    link.href=repoURL+"/issues/"+record.issue; link.rel="noreferrer";link.target="_blank";
    row.append(btn,link);$("log").append(row);
  }
}
async function runSearch(){
  if(busy)return;
  busy=true;
  const locks=["layer","randomMask","resetMask","mutate","inspectWitness","witness"];
  locks.forEach(id=>$(id).disabled=true);
  let best=good(current)?current:null;
  try{
    for(let i=0;i<128;i++){
      const m=(best?.mask||mask).split("");
      const count=i%8===0?8:1+Math.floor(Math.random()*3);
      for(let j=0;j<count;j++){
        const k=1+Math.floor(Math.random()*48);
        m[k]=String((+m[k]+1+Math.floor(Math.random()*3))%4);
      }
      try{
        const result=checkWitness(report,layer,m.join(""));
        if(good(result)&&(!best||result.ppm>best.ppm))best=result;
      }catch(e){if(e.message!=="tie")throw e}
      if(i%8===7){
        note("searchNote",(i+1)+" / 128");
        await new Promise(done=>setTimeout(done,0));
      }
    }
    change(best?.mask||mask,t("已试算 128 次，未公开提交。","128 trials complete. Nothing posted."));
  }finally{
    locks.forEach(id=>$(id).disabled=false);busy=false;
  }
}
function inspect(){
  try{
    const text=$("witness").value;
    if(text.length>4096||(text.match(/:/g)||[]).length!==3||text.includes("\\")||/\d[.eE]/.test(text))throw Error();
    const r=JSON.parse(text);
    if(Object.keys(r).length!==3||r.task!==DATA.task||typeof r.mask!=="string"||!/^0[0-3]{48}$/.test(r.mask)||
       !Number.isInteger(r.layer)||r.layer<2||r.layer>10)throw Error();
    choose(r.layer,r.mask);
    note("inputNote",$("verdict").textContent);
  }catch{note("inputNote",t("请使用整数层号 2–10、以 0 开头的 49 位相位串和正确题号。","Use an integer L from 2 to 10 and a 49-digit phase string starting with 0."),true)}
}
async function sync(){
  if(!online||document.hidden||busy)return;
  async function read(path){
    const r=await fetch(path,{credentials:"omit",cache:"no-store",signal:AbortSignal.timeout(12000)});
    if(!r.ok)throw Error();return r.json();
  }
  const [comments,next]=await Promise.allSettled([read(DATA.comments_url),read("rs.json")]);
  live=null;
  if(Array.isArray(comments.value)){
    const items=comments.value.map(r=>parseSession(r,DATA.repo,DATA.hub)).filter(r=>r?.task===DATA.task);
    live=new Map(sessionView(items,Math.floor(Date.now()/1000),DATA.ttl).view.filter(r=>r.online).map(r=>[r.seed,r.user]));
  }
  if(next.value?.task===DATA.task&&next.value.snapshot>report.snapshot){
    report=next.value;showLog();compare();
  }
  controls();
}
$("joinCopy").onclick=()=>copyClaim(joinLink.href,"L"+layer+" · ",t("针对间距编号 ","For spacing ")+"L"+layer+" (--layer "+layer+"). "+joinPrompt(joinLink.href));
$("copyAuto").onclick=()=>copyClaim(joinLink.href);
$("layer").onchange=()=>choose(+$("layer").value);
$("resetMask").onclick=()=>change(leader().mask);
$("randomMask").onclick=()=>change("0"+Array.from({length:48},()=>Math.floor(Math.random()*4)).join(""));
$("mutate").onclick=runSearch;
$("inspectWitness").onclick=inspect;
$("witness").oninput=()=>{$("saveWitness").disabled=true;note("inputNote","")};
$("saveWitness").onclick=()=>{
  const a=node("a","");a.download="witness.json";
  a.href=URL.createObjectURL(new Blob([$("witness").value+"\n"],{type:"application/json"}));
  a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1000);
};
function render(){
  translate();controls();showLog();
  if(!$("witness").value)change(mask);else compare();
  note("inputNote","");note("searchNote","");
}
render();
if(online){sync();setInterval(sync,90000);document.addEventListener("visibilitychange",sync)}

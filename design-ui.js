"use strict";
const pct=x=>(x/10000).toFixed(4)+"%";
const args=new URLSearchParams(location.search);
let row=DATA.cases.find(c=>c.id===args.get("case"))||DATA.cases[0];
const isArray=DATA.task==="crb-design-v2";
function strip(label,sites,loss,tone){
  const box=node("div"),head=node("div","between"),dots=node("div","layoutSites");
  box.style.setProperty("--tone",tone);
  head.append(node("strong","",label),node("b","",pct(1000000-loss)));
  dots.setAttribute("role","img");
  dots.setAttribute("aria-label",sites.join(", "));
  dots.title=sites.join(", ");
  for(let i=0;i<33;i++)dots.append(node("i",sites.includes(i)?"on":""));
  const bar=node("div","layoutMeter"),fill=node("i");
  fill.style.width=(1000000-loss)/10000+"%";
  bar.append(fill);
  box.append(head,dots,bar,node("span","mono",sites.join(" ")));
  return box;
}
function preview(){
  const x={task:DATA.task,case:row.id,range100:Math.round($("range").valueAsNumber*100),sin10000:Math.round($("sine").valueAsNumber*10000)};
  const valid=$("range").checkValidity()&&$("sine").checkValidity();
  $("designOutput").hidden=$("exportPoint").hidden=!valid;
  note("pointError",valid?"":t("请检查范围和小数位数。","Check the bounds and decimal places."));
  if(!valid){
    note("threshold","—");
    for(const id of ["point","loss","penalty","comparison"])note(id,"—");
    return;
  }
  const res=designCheck(x),angle=Math.asin(x.sin10000/10000)*180/Math.PI;
  note("point",(x.range100/100)+"λ · "+angle.toFixed(2)+"°");
  note("loss",pct(res.value));
  note("penalty","+"+pct(res.penalty));
  note("designJSON",JSON.stringify(x));
  const key=row.id[0],flat=key==="A";
  $("layouts").replaceChildren(
    strip(flat?t("等幅设计","Flat amplitude"):t("二阶相位设计","Quadratic phase"),res.simple,res.value,"#a14e1d"),
    strip(t("参考最优","Reference optimum"),res.optimal,0,"#006458"),
    strip(t("近均匀对照","Even spacing control"),DATA.uniform,res.uniform_loss,"#4a6489"));
  if(isArray){
    note("comparison",res.simple.join()===res.optimal.join()?t("两种模型选出了同一副阵列。","Both models chose the same array."):
      t("两种设计都用球面波参考模型评估。","Both layouts are evaluated under spherical phase."));
  }else{
    const aLoss=flat?res.value:res.peer_value,wLoss=flat?res.peer_value:res.value,gap=aLoss-wLoss;
    const signGap=(gap>0?"+":"")+pct(gap),who=gap>0?t("A 更大","A costlier"):gap<0?t("W 更大","W costlier"):t("相同","Tie");
    note("comparison",t("同一点配对对照 · ","Same-point pair · ")+"A "+pct(aLoss)+" · W "+pct(wLoss)+" · A−W "+signGap+" ("+who+")");
  }
  const limit=row.best?.value??row.floor;
  note("threshold",row.id+" · "+t("需超过 ","Beat ")+pct(limit)+" · "+
    (res.value>limit?t("超过当前页面纪录","Above this snapshot"):t("未超过纪录","No improvement")));
}
function choose(r,x){
  row=r;
  $("range").min=r.band[0]/100;$("range").max=r.band[1]/100;
  $("range").value=x.range100/100;$("sine").value=x.sin10000/10000;
  if(location.protocol!=="file:"){
    const u=new URL(location.href);
    u.searchParams.set("case",r.id);
    history.replaceState(null,"",u);
  }
  note("joinFeedback","");$("joinManual").hidden=true;
  render();
}
function render(){
  translate();
  note("designCode",isArray?"C-MA-003-Quadratic-Wavefront-Loss / V2":"C-MA-004-Amplitude-Phase-Shortcuts / V2");
  $("designData").href=isArray?"crb.json":"assumptions.json";
  $("joinLink").href="@SNR_SITE@"+row.prompt;
  $("designCases").replaceChildren();
  $("designRecords").replaceChildren();
  for(const c of DATA.cases){
    const btn=node("button","",c.id);
    btn.setAttribute("aria-pressed",String(c===row));
    btn.onclick=()=>choose(c,c.reference);
    $("designCases").append(btn);
    const result=c.best||c.baseline,x=c.best?.candidate||c.reference;
    const card=node("div"),replay=node("button","",c.id+" · "+(c.best?t("纪录","Record"):t("基准","Control")));
    replay.append(node("b","",pct(result.value)),node("span","mono",x.range100/100+"λ · sin θ "+x.sin10000/10000));
    if(!isArray&&typeof result.peer_value==="number"){
      const aL=c.id[0]==="A"?result.value:result.peer_value,wL=c.id[0]==="A"?result.peer_value:result.value,dL=aL-wL;
      replay.append(node("span","mono","A "+pct(aL)+" · W "+pct(wL)+" · A−W "+(dL>0?"+":"")+pct(dL)));
    }
    replay.onclick=()=>{choose(c,x);$("designCases").scrollIntoView({block:"start"})};
    card.append(replay);
    for(const r of DATA.records.filter(r=>r.case===c.id)){
      const a=node("a","","#"+r.issue+" @"+r.user+" · "+pct(r.value));
      a.href=repoURL+"/issues/"+r.issue;
      card.append(node("br"),a);
    }
    $("designRecords").append(card);
  }
  note("modelPair",isArray?t("增益已知，等幅。用二阶相位选阵列，再用球面相位评估。","Known gain and flat amplitude. Design for quadratic phase and evaluate under spherical phase."):
    (row.id[0]==="A"?t("A 组只忽略幅度变化。","A ignores only amplitude variation. "):t("W 组只近似相位。","W approximates only phase. "))+
    t("复增益未知。参考模型为球面相位与 1/D 扩散。","Gain is unknown. The reference uses spherical phase and 1/D spreading."));
  note("boundaryNote",isArray?t("注意：二阶相位曲率误差随距离缩短、偏角增大而单调放大，因此 C32/C64/C128 的盒内最大值自然落在区间角点 (R_min, ±0.75)，宜作边界参考基准。",
    "Note: Quadratic-phase curvature error grows toward minimum range and maximum |sin θ|, so C32/C64/C128 box maxima naturally sit at the domain corner (R_min, ±0.75); treat these as boundary references."):
    t("注意：W（二阶相位）最坏点同样偏向边界 (R_min, ±0.75)，导致 A 与 W 单项纪录不在同一位置；比较两类简化时请以同一点的配对读数与下表为准。",
      "Note: W (quadratic phase) worst points also concentrate near (R_min, ±0.75), so A and W single-case records sit at different points; always compare A and W at the same (R, sin θ) via the paired readout and table below."));
  const pairedSec=$("pairedSection"),pairedRows=$("pairedRows");
  if(pairedSec&&pairedRows){
    pairedSec.hidden=isArray||!DATA.paired_grid?.length;
    pairedRows.replaceChildren();
    if(!pairedSec.hidden){
      for(const p of DATA.paired_grid){
        const tr=node("tr"),btn=node("button","",(p.range100/100)+"λ, "+(p.sin10000/10000).toFixed(4));
        btn.onclick=()=>{
          const targetCase=DATA.cases.find(c=>c.id==="A"+p.band)||row;
          choose(targetCase,{task:DATA.task,case:targetCase.id,range100:p.range100,sin10000:p.sin10000});
          $("designCases").scrollIntoView({block:"start"});
        };
        const td0=node("td");td0.append(btn);
        const signD=(p.diff>0?"+":"")+pct(p.diff);
        const winner=p.diff>0?"A":p.diff<0?"W":"=";
        tr.append(td0,node("td","",pct(p.a_loss)),node("td","",pct(p.w_loss)),node("td","",signD),node("td","",winner));
        pairedRows.append(tr);
      }
    }
  }
  note("domain",row.band.map(n=>n/100).join("–")+"λ · |sin θ| ≤ 0.75");
  note("oldCount",t("v1 排名翻转 · 历史成果 ","v1 ranking reversals · archived results ")+DATA.history.length);
  $("oldData").href="../"+DATA.archive;
  $("pastRecords").replaceChildren();
  for(const item of DATA.history){
    const a=node("a","","#"+item.issue+" @"+item.user+" · "+pct(item.value));
    a.href=repoURL+"/issues/"+item.issue;
    $("pastRecords").append(a);
  }
  preview();
}
$("resetDesign").onclick=()=>choose(row,row.reference);
$("compute").onclick=preview;
for(const id of ["range","sine"])$(id).oninput=()=>{
  $("exportPoint").hidden=$("designOutput").hidden=true;
  for(const name of ["point","loss","penalty","comparison","threshold"])note(name,"—");
  note("pointError",t("输入已修改，请重新计算。","Inputs changed. Recompute both designs."));
};
$("saveDesign").onclick=()=>{
  const link=node("a");
  link.download=row.id+".json";
  link.href=URL.createObjectURL(new Blob([$("designJSON").textContent],{type:"application/json"}));
  link.click();setTimeout(()=>URL.revokeObjectURL(link.href),1000);
};
$("localCase").onclick=()=>{
  const link=$("joinLink").href;
  copyClaim(link,"",t("请按 "+link+" 在本地搜索一个设计点，返回候选 JSON、信息损失与 CRB 增幅。不要公开认领或提交。",
    "Follow "+link+" locally. Return candidate JSON, information loss and CRB increase. No claims or public writes."));
};
choose(row,row.reference);

"use strict";
function longestRun(mask) {
  let run=0,best=0;
  for(const ok of mask){
    run=ok?run+1:0;
    best=Math.max(best,run);
  }
  return best;
}
function screen(d,tau) {
  const classify=(lo,hi)=>lo>=tau+1e-10?"pass":hi<tau-1e-10?"fail":"unknown";
  const bare=d.overlap.map(x=>classify(x,1));
  const row=d.lo.map((x,i)=>classify(x,d.hi[i]));
  const truth=d.full.map(x=>x>=tau?"pass":"fail");
  const confirmed=a=>longestRun(a.map(v=>v==="pass"));
  return {bare,row,truth,lower:confirmed(row),upper:longestRun(row.map(v=>v!=="fail")),
          overlap:confirmed(bare),full:confirmed(truth)};
}
function inspect(){
  const d=DATA.profiles[$("taper").value],i=Number($("sample").value);
  $("position").textContent="#"+i;
  $("bands").style.setProperty("--idx",i);
  const pct=x=>(x*100).toFixed(4)+"%";
  $("values").textContent=t("重叠下界 ","Overlap bound ")+pct(d.overlap[i])+"  ·  "+
    t("投影区间 ","Row interval ")+pct(d.lo[i])+" – "+pct(d.hi[i])+"  ·  "+
    t("全场 ","Full field ")+pct(d.full[i]);
}
function render(){
  translate();
  const key=$("taper").value,tau=Number($("threshold").value)/100;
  const d=DATA.profiles[key],r=screen(d,tau),base=screen(DATA.profiles.uniform,tau);
  for (const name of ["bare","row","truth"]){
    $(name).replaceChildren(...r[name].map(v=>node("i",v)));
  }
  $("credit").textContent=(key==="uniform"?t("等权","Uniform"):"#"+key+" ↗")+" ["+d.amps.join(", ")+"]";
  $("credit").href=key==="uniform"?"../audits/airy.html":repoURL+"/issues/"+key;
  const interval=a=>a.lower===a.upper?String(a.lower):a.lower+"–"+a.upper;
  $("bareRun").textContent="≥ "+r.overlap;
  $("rowRun").textContent=interval(r);
  $("truthRun").textContent=r.full;
  const gap=r.lower-base.upper;
  const undecided=r.row.filter(v=>v==="unknown").length;
  $("insight").textContent=(key==="uniform"
    ?t("等权参考有 "+undecided+" 个采样点仍无法判定。","The uniform reference leaves "+undecided+" targets unresolved.")
    :t("等权参考的最长段为 "+interval(base)+" 点。","The uniform reference spans "+interval(base)+" samples. ")+
      (gap>0?t("仅看投影区间，#"+key+" 至少多覆盖 "+gap+" 个连续采样点。","#"+key+" gains at least "+gap+" consecutive samples from the intervals alone."):
      t("当前区间不能推出该方案优于等权。","These intervals do not show a gain over uniform weights.")))+
    (key==="uniform"?"":t("完整场复算的长度差为 "," Full-field difference ")+(r.full-base.full)+t(" 点。"," samples."));
  inspect();
}
for(const id of ["taper","threshold"]) $(id).onchange=render;
$("sample").oninput=inspect;
for(const el of document.querySelectorAll(".cdTrack")){
  el.onclick=e=>{
    const box=el.getBoundingClientRect();
    $("sample").value=Math.floor(91*(e.clientX-box.left)/box.width);
    inspect();
  };
}
render();

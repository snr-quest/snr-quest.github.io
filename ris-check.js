"use strict";
// A second implementation. All angular comparisons and contrasts use integers.
const risLimits={T08:8000,T10:10000,T12:12000,T15:15000};
function risCurve(d,lo,hi,k=0){
  const main=[],mirror=[];
  d.angle_udeg.forEach((u,i)=>{
    const a=u-k*100000;
    if(25000000<=a&&a<=35000000)main.push(i);
    if(lo*100000<=a&&a<=hi*100000)mirror.push(i);
  });
  if(!main.length||!mirror.length)throw Error("grid");
  return d.mdB.map(row=>Math.max(...main.map(i=>row[i]))-Math.max(...mirror.map(i=>row[i])));
}
function risKeys(x,fields){
  if(x?.task!=="ris-300-v1"||typeof x.case!=="string"||!Object.hasOwn(risLimits,x.case)||
     Object.keys(x).sort().join()!==fields)throw Error("format");
}
function risBand(x,slice){
  risKeys(x,"case,end,left,right,role,start,task");
  const i=slice.GHz.indexOf(x.start),j=slice.GHz.indexOf(x.end);
  if(x.role!=="challenger"||i<0||j-i<2||![x.left,x.right].every(Number.isInteger)||
     x.left< -360||x.left> -330||x.right< -270||x.right> -240)throw Error("format");
  const cut=d=>risCurve(d,x.left,x.right).slice(i,j+1),sim=cut(slice.sim),meas=cut(slice.meas);
  const t=risLimits[x.case],value=Math.min(...sim.map((s,n)=>Math.min(s-t,t-meas[n])));
  return {sim,meas,count:sim.length,value};
}
function risStress(x,slice){
  const i=slice.GHz.indexOf(x.start),j=slice.GHz.indexOf(x.end)+1;
  let best;
  // Visit smaller |shift| first, negative first in ties.
  for(let n=0;n<=20;n++){
    const shift=n%2?-(n+1)/2:n/2;
    const corrected=risCurve(slice.meas,x.left,x.right,shift).slice(i,j).map(v=>v+1000);
    const rescued=corrected.filter(v=>v>=risLimits[x.case]).length;
    const value=Math.min(...corrected),count=corrected.length;
    const state=rescued===count?"cleared":rescued?"narrowed":"robust";
    if(!best||rescued>best.rescued||(rescued===best.rescued&&value>best.value))
      best={shift,corrected,rescued,count,value,state};
  }
  return best;
}
function risImproves(x,result,data){
  if(x.case==="T10"&&x.start>=298&&x.end<=306)return false;
  return ![data.demo,...data.records].some(r=>r.candidate.role==="challenger"&&
    r.candidate.case===x.case&&r.count>=result.count&&r.value>=result.value);
}
function risCheck(x,data,slice,eligible=false){
  if(x?.role==="challenger"){
    const r=risBand(x,slice);
    if(r.value<=0||(eligible&&!risImproves(x,r,data)))throw Error("threshold");
    return r;
  }
  risKeys(x,"case,corrected,digest,issue,role,shift,task");
  const p=data.records.find(r=>r.issue===x.issue&&r.digest===x.digest&&r.role==="challenger");
  if(x.role!=="defender"||!p||p.case!==x.case||risBand(p.candidate,slice).value<=0)throw Error("target");
  if(eligible&&!data.pending.includes(x.issue))throw Error("duplicate");
  const s=risStress(p.candidate,slice);
  if(s.shift!==x.shift||!Array.isArray(x.corrected)||x.corrected.length!==s.count||
     !s.corrected.every((v,i)=>x.corrected[i]===v))throw Error("certificate");
  return s;
}

"use strict";
const airyLimits={H70:700000,H75:750000,H80:800000,H83:830000};
function airyGcd(a,b){return b?airyGcd(b,a%b):a}
function airyProfile(amps,data,shift=0){
  const index=data.offset_mm.indexOf(shift);
  if(index<0)throw Error("offset");
  return data.rows.map(row=>{
    const m=row.masks[index];
    let d=0,q=0,k=0;
    for(let i=0;i<8;i++){
      d+=amps[i]*amps[i]*m.d[i];
      for(let j=i;j<8;j++)q+=amps[i]*amps[j]*m.q[k++];
    }
    if(!Number.isSafeInteger(q)||!Number.isSafeInteger(d)||d<=0)throw Error("grid");
    return Number(BigInt(Math.max(q,0))*1000000n/BigInt(d));
  });
}
function airyBest(values,limit,data,base=0){
  let best={count:0,value:0,first:base,last:base-1};
  for(let i=0;i<values.length;){
    if(values[i]<limit||data.rows[base+i].upper_milli<2000000){i++;continue}
    const first=i;
    let value=1000000;
    while(i<values.length&&values[i]>=limit&&data.rows[base+i].upper_milli>=2000000)
      value=Math.min(value,values[i++]);
    const r={count:i-first,value,first:base+first,last:base+i-1};
    if(airyBetter(r,best))best=r;
  }
  return best;
}
function airyBetter(a,b){return a.count>b.count||a.count===b.count&&a.value>b.value}
function airyStress(x,data){
  const t=airyLimits[x.case],b=airyBest(airyProfile(x.amps,data),t,data);
  if(b.count<5)throw Error("threshold");
  let worst;
  for(const shift of [0,-20,20,-40,40]){
    const corrected=airyProfile(x.amps,data,shift).slice(b.first,b.last+1);
    const count=airyBest(corrected,t,data,b.first).count,value=Math.min(...corrected);
    const state=count===b.count?"robust":count>=5?"narrowed":"broken";
    const s={count,value,shift,corrected,state};
    if(!worst||airyBetter(worst,s))worst=s;
  }
  return worst;
}
function airyFloor(x,book){
  return book.records.filter(r=>r.role==="challenger"&&r.case===x.case).at(-1)||book.controls[x.case];
}
function airyCheck(x,book,data,eligible=false){
  if(x?.task!=="airy-128-v1"||typeof x.case!=="string"||!Object.hasOwn(airyLimits,x.case))throw Error("format");
  const keys=Object.keys(x).sort().join();
  if(x.role==="challenger"){
    if(keys!=="amps,case,role,task"||!Array.isArray(x.amps)||x.amps.length!==8||
       x.amps.some(v=>!Number.isInteger(v)||v<1||v>16)||x.amps.reduce(airyGcd)!==1)throw Error("format");
    const r=airyBest(airyProfile(x.amps,data),airyLimits[x.case],data);
    if(r.count<5||eligible&&!airyBetter(r,airyFloor(x,book)))throw Error("threshold");
    return r;
  }
  if(x.role!=="defender"||keys!=="case,corrected,digest,issue,role,shift,task")throw Error("format");
  const parent=book.records.find(r=>r.issue===x.issue&&r.role==="challenger"&&r.case===x.case&&r.digest===x.digest);
  if(!parent)throw Error("target");
  if(eligible&&!book.pending.includes(x.issue))throw Error("duplicate");
  const r=airyStress(parent.candidate,data);
  if(x.shift!==r.shift||!Array.isArray(x.corrected)||x.corrected.length!==r.corrected.length||
     r.corrected.some((v,i)=>x.corrected[i]!==v))throw Error("certificate");
  return r;
}

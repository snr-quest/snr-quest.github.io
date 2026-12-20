"use strict";
const spBits={B04:4,B06:6,B08:8,B09:9},spK={B04:1,B06:6,B08:30,B09:30};
const spSinc=x=>x?Math.sin(x)/x:1;
const spH=Math.PI/24,spT=2*Math.PI/3;
function spQ(v){
  const z=(v*spH/2)**2;
  return z*(1/6-z*(1/120-z*(1/5040-z*(1/362880-z/39916800))));
}
function spModel(x){
  if(x?.task!=="error-sensing-v2"||typeof x.case!=="string"||!Object.hasOwn(spBits,x.case)||
    x.role!=="challenger"||Object.keys(x).sort().join()!=="case,role,shape,task"||
    !Array.isArray(x.shape)||x.shape.length<4||x.shape.length>15||!x.shape.every(Number.isSafeInteger))throw Error("format");
  const [n,d,p,...w]=x.shape,k=spK[x.case],bits=spBits[x.case];
  if(n!==k+w.length||d<1||d>20||p<25||p>250||w.some(v=>Math.abs(v)>100)||!w.some(Boolean))throw Error("format");
  const u=3/(4*n),delta=u*d/1000,anchor=p/1000,lo=u-delta,hi=(2*n-1)*u+delta,c=spQ(lo);
  if(!(delta>0&&delta<u&&hi<Math.PI/spT&&spT/spH===16&&hi*spH/2<.1&&k<n&&n+k<2*n))throw Error("hypotheses");
  const scale=w.reduce((s,v)=>s+Math.abs(v),0);
  const bands=Array.from({length:n},(_,j)=>{
    const theta=(2*j+1)*Math.PI/(2*n),freq=(2*j+1)*u;
    const b=w.reduce((s,v,i)=>s+v*Math.sin((k+i+1)*theta),0)/scale;
    return {b,theta,freq,top:c/spQ(freq-delta),bottom:c/spQ(freq+delta)};
  });
  const cap=anchor+bands.reduce((s,r)=>s+Math.abs(r.b)*r.top,0);
  return {k,n,bits,w,u,delta,anchor,lo,hi,c,bands,cap};
}
function spSignals(x){
  const model=spModel(x),{k,n,bits,w,delta,hi,c,bands,cap}=model;
  const samples=2*k+1;
  const err=bands.reduce((s,r)=>s+Math.abs(r.b)*(r.top-r.bottom),0)/cap;
  let sum=0;
  for(let m=1;m<=k;m++){
    const g=bands.reduce((s,r)=>s+r.b*r.top*Math.sin(m*r.theta),0);
    sum+=(g*spSinc(delta*spT*m)/cap)**2;
  }
  const lower=Math.floor(1e6*(Math.sqrt(2*sum/samples)-err-1e-8));
  const energy=bands.reduce((s,r)=>s+(r.b*r.bottom)**2,0)*Math.PI/(2*delta*samples);
  const continuous=Math.floor(1e6*(Math.sqrt(energy)/cap-1e-8));
  const upper=Math.ceil(1e6*(spH*hi/(2**(bits+1)*Math.sqrt(c*(2-c)))+1e-8));
  const first=k+1+w.findIndex(v=>v!==0);
  return {lower,continuous,upper,samples,first,value:Math.min(lower,continuous)-upper};
}
// Direct quadrature of the spectrum and centered cell, including extra samples.
// No assumption that the outputs agree is used in computing these observations.
function spReplay(x){
  const {k,n,bits,w,delta,anchor,lo,hi,bands}=spModel(x);
  const weights=Array.from({length:33},(_,i)=>(i===0||i===32?1:i%2?4:2)/96);
  const q=v=>weights.reduce((s,t,i)=>s+t*2*Math.sin(v*spH*i/128)**2,0),c=q(lo);
  const cap=bands.reduce((s,r)=>s+Math.abs(r.b)*c/q(r.freq-delta),anchor);
  const sources=[];
  let energy=0;
  bands.forEach(({freq,b},j)=>weights.forEach((z,i)=>{
    const u=freq+delta*(i/16-1),gain=c/q(u)/cap;
    const avg=weights.reduce((s,t,l)=>s+t*Math.cos(u*spH*(l-16)/32),0);
    energy+=z*(gain*b)**2;
    sources.push({u,a:z*gain*b,e:j?0:z*gain*anchor,avg});
  }));
  const rows=[];
  for(let m=-k;m<=n;m++){
    let odd=0,even=0,oddAvg=0,evenAvg=0;
    for(const {u,a,e,avg} of sources){
      const term=a*Math.sin(u*m*spT),v=e?e*Math.cos(u*m*spT):0;
      odd+=term;even+=v;oddAvg+=term*avg;evenAvg+=v*avg;
    }
    const plus=even+odd,minus=even-odd;
    rows.push({m,plus,minus,a:plus-(evenAvg+oddAvg),b:minus-(evenAvg-oddAvg),odd});
  }
  const samples=2*k+1,windowRows=rows.slice(0,samples);
  if(windowRows.some(r=>Math.abs(r.a-r.b)>1e-11))throw Error("collision");
  const probes=rows.slice(samples).map(r=>Math.abs(r.a-r.b)<1e-11?0:Math.sign(r.a-r.b));
  if(probes.some((v,i)=>v!==Math.sign(w[i])))throw Error("probe");
  const rms=Math.sqrt(windowRows.reduce((s,r)=>s+r.odd*r.odd,0)/samples);
  const l2=Math.sqrt(Math.PI*energy/(2*delta*samples));
  const rhs=spH*hi/(2**(bits+1)*Math.sqrt(c*(2-c)));
  const score=spSignals(x);
  if(rms<score.lower/1e6||l2<score.continuous/1e6||rhs>score.upper/1e6)throw Error("replay");
  return {checks:[samples,...[rms,l2,rhs].map(v=>Math.round(1e5*v))],probes,rows};
}
function spFloor(x,book){
  return book.records.filter(r=>r.role==="challenger"&&r.case===x.case).at(-1)?.value??book.floors[x.case];
}
function spCheck(x,book,eligible=false){
  if(x?.task!=="error-sensing-v2"||typeof x.case!=="string"||!Object.hasOwn(spBits,x.case))throw Error("format");
  if(x.role==="challenger"){
    const score=spSignals(x);
    if(score.value<=0||eligible&&score.value<=spFloor(x,book))throw Error("threshold");
    spReplay(x);
    return score;
  }
  if(x.role!=="defender"||Object.keys(x).sort().join()!=="case,checks,digest,issue,probes,role,task")throw Error("format");
  const parent=book.records.find(r=>r.issue===x.issue&&r.digest===x.digest&&r.case===x.case&&r.role==="challenger");
  if(!parent)throw Error("target");
  if(eligible&&!book.pending.includes(x.issue))throw Error("duplicate");
  const {first:value}=spSignals(parent.candidate),{checks,probes}=spReplay(parent.candidate);
  const eq=(a,b)=>Array.isArray(a)&&a.length===b.length&&b.every((v,i)=>v===a[i]);
  if(!eq(x.checks,checks)||!eq(x.probes,probes))throw Error("certificate");
  return {value,checks,probes,state:"finite_only"};
}

"use strict";
const spBits={B04:4,B06:6,B08:8,B09:9};
const spRails=[60000,30000,15000,7500,3750,1875,1200,960,840,720,600,480];
const spSinc=v=>v===0?1:Math.sin(v)/v;
const spQ=v=>1-spSinc(v*Math.PI/48);
function spCodes(y,bits,rail){
  const radius=rail/1e6,step=radius*2/(2**bits);
  if(y.some(v=>Math.abs(v)>=radius||Math.abs(v-Math.round(v/step)*step)<=1e-10))return null;
  return y.map(v=>Math.floor(v/step)+2**(bits-1));
}
function spSignals(x){
  const a=x.tones,bits=spBits[x.case],H=Math.PI/24,T=Math.PI*2/3;
  if(x.role!=="challenger"||!bits||!Array.isArray(a)||![3,6,9,12].includes(a.length)||
     !a.every(Number.isSafeInteger))throw Error("format");
  const band=[];
  let weight=0,err=0;
  for(let i=0;i<a.length;i+=3){
    const k=a[i],phase=a[i+1],w=a[i+2];
    if(k<800||k>1200||i&&k-a[i-3]<3||phase< -1799||phase>1800||w<1||w>100)throw Error("format");
    weight+=w;
    const c=spQ((k-1)/1000);
    band.push({u:k/1000,phase:phase*Math.PI/1800,w:w/100,c});
    err+=w*(1-c/spQ((k+1)/1000))/100;
  }
  if(weight!==100)throw Error("format");
  function evalAt(t,residual){
    return spSinc(t/1000)*band.reduce((sum,b)=>sum+b.w*Math.cos(b.u*t+b.phase)*(residual?b.c:1),0);
  }
  const raw=Array.from({length:61},(_,j)=>evalAt((j-30)*T,false));
  const y=raw.map((_,j)=>evalAt((j-30)*T,true));
  const peak=Math.max(...raw.map(Math.abs),...band.map(b=>Math.abs(evalAt(-b.phase/b.u,false))));
  const rms=Math.sqrt(raw.reduce((s,v,i)=>s+(v-raw[60-i])**2,0)/244);
  const lo=(a[0]-1)/1000,hi=(a.at(-3)+1)/1000;
  const lower=Math.floor(1e6*(rms-err-1e-8));
  const upper=Math.ceil(1e6*(H*hi/(2**(bits+1)*Math.sqrt(1-spSinc(lo*H/2)**2))+1e-8));
  const codes=spCodes(y,bits,spRails[0]),budget=H*hi*(peak-err)/2>=.06+1e-8;
  const splits=spRails.map(r=>{
    const z=spCodes(y,bits,r);
    return z?z.filter((v,i)=>v!==z[60-i]).length:-1;
  });
  return {raw,y,budget,lower,upper,codes,value:lower-upper,splits};
}
function spFloor(x,book){
  return book.records.filter(r=>r.role==="challenger"&&r.case===x.case).at(-1)?.value??book.floors[x.case];
}
function spCheck(x,book,eligible=false){
  if(x?.task!=="error-sensing-v1"||typeof x.case!=="string"||!Object.hasOwn(spBits,x.case))throw Error("format");
  const keys=Object.keys(x).sort().join();
  if(x.role==="challenger"){
    if(keys!=="case,role,task,tones")throw Error("format");
    const {lower,upper,value,codes,splits,budget}=spSignals(x);
    if(!budget||splits[0]!==0||value<=0||eligible&&value<=spFloor(x,book))throw Error("threshold");
    return {lower,upper,value,codes};
  }
  if(x.role!=="defender"||keys!=="case,codes,digest,issue,role,splits,task")throw Error("format");
  const parent=book.records.find(r=>r.issue===x.issue&&r.digest===x.digest&&r.case===x.case&&r.role==="challenger");
  if(!parent)throw Error("target");
  if(eligible&&!book.pending.includes(x.issue))throw Error("duplicate");
  const {codes}=spCheck(parent.candidate,book),{splits}=spSignals(parent.candidate);
  const eq=(a,b)=>Array.isArray(a)&&a.length===b.length&&b.every((v,i)=>v===a[i]);
  if(!eq(x.codes,codes)||!eq(x.splits,splits))throw Error("certificate");
  const value=Math.max(...splits);
  return {value,codes,splits,state:value?"separated":"same"};
}

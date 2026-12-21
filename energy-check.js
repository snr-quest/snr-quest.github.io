"use strict";
// Browser replay. The Python acceptance path computes the floors with rationals.
function energyFloor(x,book){
  return Math.max(book.floors[x.case],...book.records.filter(r=>r.case===x.case&&r.role==="challenger").map(r=>r.value));
}
function energyScore(x,book){
  const [carrier,width,odd]=x.shape;
  const w=carrier/1e5,d=width/1e4,a=odd/1e6,L=book.envelope_ppm[width-240]/1e6;
  const pl=3.14159,pu=3.14160,lo=w-2*d,hi=w+2*d;
  const down=x=>Math.floor(x*1e6+1e-9);
  const energy=Math.floor(book.envelope_ppm[width-240]*1e6/(1e6+odd));
  const q=(lo*pl/48)**2/6-(lo*pu/48)**4/120;
  const e=pu*hi/24576/Math.sqrt(q*(2-q));
  const res={energy,rhs:down(e)+1};
  if(!odd){
    const peak=1-(pu*d/(2*w))**2/3,ratio=pu*hi*512/(24*24*peak);
    const sinlo=2*pl*w/3-(2*pu*w/3)**3/6;
    const s2=((1+L)/(2*d)-1-1/sinlo)/122;
    Object.assign(res,{sigma:down(Math.sqrt(s2)),step_ratio:down(ratio)+1,
      value:w>hi*peak||ratio>=1||s2<=e*e?0:999999-down(122/pl*e/Math.sqrt(s2-e*e))});
  }else{
    const peak=(down(Math.sqrt(4*a/3))+1)/1e6;
    res.half=down(Math.sqrt(a*pl/(3*d*61)));
    res.rhs=down(e*(1+peak))+1;
    res.value=w+hi*peak>hi?0:res.half-res.rhs;
  }
  return res;
}
function energyReplay(x){
  const [u,v,odd]=x.shape,w=u/1e5,d=v/1e4,h=Math.PI/24;
  const sinc=y=>y?Math.sin(y)/y:1;
  let c=0,s=0;
  const step=20*Math.PI/512;
  for(let j=0;j<=512;j++){
    const t=j*step,a=sinc(d*t)**4*(j===0||j===512?1:j%2?4:2);
    c+=a*Math.cos(w*t)**2;s+=a*Math.sin(w*t)**2;
  }
  const rhs=h*(w+2*d)*(1+Math.sqrt(4*odd/3e6))/1024/Math.sqrt(1-sinc((w-2*d)*h/2)**2);
  const checks=[2*step*d/Math.PI*c,2*step*d/Math.PI*s,rhs].map(n=>Math.floor(n*1e6));
  return {checks,value:Math.floor(Math.min(checks[0],checks[1])*1e6/(1e6+odd))};
}
function energyCheck(x,book,eligible=false){
  if(x?.task!=="window-energy-v1"||typeof x.case!=="string"||!Object.hasOwn(book.limits,x.case))throw Error("format");
  const keys=Object.keys(x).sort().join();
  if(x.role==="challenger"){
    if(keys!=="case,role,shape,task"||!Array.isArray(x.shape)||x.shape.length!==3||!x.shape.every(Number.isSafeInteger))throw Error("format");
    const [w,d,a]=x.shape;
    if(w<18000||w>29000||d<240||d>470||a<0||a>90000||(a===0)!==x.case.endsWith("Q"))throw Error("format");
    const r=energyScore(x,book);
    if(r.energy<book.limits[x.case]*10000||r.value<=0||eligible&&r.value<=energyFloor(x,book))throw Error("threshold");
    return r;
  }
  if(keys!=="case,checks,digest,issue,role,task"||x.role!=="defender")throw Error("format");
  const parent=book.records.find(r=>r.issue===x.issue&&r.digest===x.digest&&r.case===x.case&&r.role==="challenger");
  if(!parent)throw Error("target");
  if(eligible&&!book.pending.includes(x.issue))throw Error("duplicate");
  const result=energyReplay(parent.candidate);
  if(JSON.stringify(result.checks)!==JSON.stringify(x.checks))throw Error("certificate");
  return result;
}

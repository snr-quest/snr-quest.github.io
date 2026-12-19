"use strict";
// IQ integers denote 10^-9 in complex amplitude. Use BigInt for squared norms.
function simDelta(iq){
  return [0,1].map(j=>iq[j]-iq[2+j]-iq[4+j]+iq[6+j]);
}
function simBound(iq,epsilon){
  const [x,y]=simDelta(iq).map(BigInt),s=x*x+y*y;
  let n=BigInt(Math.floor(Math.sqrt(Number(s))));
  while(n*n>s)n--;
  while((n+1n)*(n+1n)<=s)n++;
  return Math.max(0,Number(n/4n)-epsilon);
}
function simChoice(iq){
  const powers=[0,2,4,6].map(j=>BigInt(iq[j])**2n+BigInt(iq[j+1])**2n);
  const peak=powers.reduce((a,b)=>a>b?a:b);
  const mask=powers.reduce((s,v,i)=>s+(v===peak?1<<i:0),0);
  return [mask,Number((peak-powers[2])*1000000n/peak)];
}
// Iterate the two incident modal amplitudes. The loop contracts by at least 17/32 each trip.
function simWaves(p,k,deg){
  const angle=deg*Math.PI/180,c=Math.cos(angle),s=Math.sin(angle);
  const out=[];
  for(let state=0;state<4;state++){
    const [xr,xi]=state&2?[-s,c]:[c,s], [yr,yi]=state&1?[-s,c]:[c,s];
    const x=p*(xr*xr-xi*xi),y=2*p*xr*xi,z=p*(yr*yr-yi*yi),w=2*p*yr*yi;
    const b0=xr/4,b1=xi/4,b2=(3*yr-4*yi)/20,b3=(4*yr+3*yi)/20;
    let a=b0,b=b1,d=b2,e=b3;
    for(let t=0;t<60;t++){
      const r=a/8+k*d,i=b/8+k*e,u=k*a+d/8,v=k*b+e/8;
      a=b0+x*r-y*i;b=b1+x*i+y*r;d=b2+z*u-w*v;e=b3+z*v+w*u;
    }
    out.push(Math.round((a+d)*2.5e8),Math.round((b+e)*2.5e8));
  }
  return out;
}
function simSolve(kind,row,epsilon){
  if(kind==="A")return simDelta(row.iq);
  if(kind==="B")return [simBound(row.iq,epsilon)];
  if(kind==="C")return simWaves(row.p,row.k,30);
  if(kind==="D")return simChoice(row.iq);
  if(kind!=="E")throw Error("Unknown family");
  const losses=Array.from({length:180},(_,d)=>simChoice(simWaves(row.p,row.k,d))[1]);
  const worst=Math.max(...losses);
  return [losses.filter(v=>v>0).length,worst,losses.indexOf(worst)];
}
function verifySim(task,id,row,epsilon,raw){
  // Only three top-level keys, each a plain ASCII token, and integer data.
  if(raw.length>4096||raw.includes("\\")||(raw.match(/:/g)||[]).length!==3||
     /[.]/.test(raw)||/\d[eE][+\-]?\d/.test(raw))throw Error("Syntax");
  const cert=JSON.parse(raw);
  if(!cert||cert.task!==task||cert.id!==id||Object.keys(cert).length!==3||
     !Array.isArray(cert.data)||!cert.data.every(Number.isSafeInteger))throw Error("Schema");
  const expected=simSolve(id[0],row,epsilon);
  return expected.length===cert.data.length&&expected.every((v,i)=>v===cert.data[i]);
}
if(typeof module!=="undefined")module.exports={simDelta,simBound,simChoice,simWaves,simSolve,verifySim};

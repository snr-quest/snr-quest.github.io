"use strict";
// C-MA-004-Amplitude-Phase-Shortcuts. Only integer results determine rank. Display conversions use Number.
const nfModels={
  known:[true,false,false,false],free:[true,true,false,false],
  absolute:[true,false,true,false],decay:[true,true,false,true],
  fresnel:[false,true,false,true],control:[true,true,true,false]
};
const nfGroups={G:["known","free"],P:["known","absolute"],A:["free","decay"],W:["fresnel","decay"]};
const nfScale=10n**18n;
function nfSqrt(n){
  let a=n,b=(a+1n)/2n;
  while(b<a){a=b;b=(a+n/a)/2n}
  return a;
}
const nfCos=nfSqrt(3n*nfScale**2n)/2n;
const nfCache=new Map();
function nfMoments(model,distance){
  const key=model+"-"+distance;
  if(nfCache.has(key))return nfCache.get(key);
  const r=BigInt(2*distance),pi=3141592653589793238n,S=nfScale;
  const [sphere,,absolute,spread]=nfModels[model];
  const result=Array.from({length:33},(_,i)=>{
    const m=BigInt(i),d2=r*r-r*m+m*m,d=nfSqrt(d2*S*S);
    const w=spread?r*r*S/d2:S;
    const x=spread?r*m*nfCos/d2:0n,y=spread?-((2n*r-m)*S/d2):0n;
    const u=sphere?pi*m*nfCos*r/d:pi*m*nfCos*(2n*r+m)/(2n*r*S);
    const v=(sphere?2n*pi-pi*(2n*r-m)*S/d:3n*pi*m*m/(4n*r*r))-(absolute?2n*pi:0n);
    return [w,w*x,w*y,w*u,w*v,w*(x*x+u*u),w*(x*y+u*v),w*(y*y+v*v)];
  });
  nfCache.set(key,result);
  return result;
}
function nfInfo(sites,distance,model){
  const moments=nfMoments(model,distance);
  const sums=Array(8).fill(0n);
  for(const m of sites)for(let i=0;i<8;i++)sums[i]+=moments[m][i];
  let [w,x,y,u,v,p,c,q]=sums;
  if(nfModels[model][1]){
    p=p*w-x*x-u*u;c=c*w-x*y-u*v;q=q*w-y*y-v*v;
  }else w=1n;
  const det=p*q-c*c;
  if(q<=0n||det<=0n)throw Error("singular");
  return [det,w*q];
}
function nfAdvantage([a,b],[c,d]){
  const num=c*b*1000000n,den=a*d;
  return Number(1000000n-(num+den-1n)/den);
}
function nfVariance([n,d]){
  return Number(d*nfScale**3n)/Number(2n*n);
}
function assumptionCheck(obj){
  if(!obj||Object.keys(obj).sort().join()!=="a,b,case,task"||obj.task!=="nf-assumptions-v1"||
     typeof obj.case!=="string"||!/^([GPAW])(32|64|128|ALL)$/.test(obj.case))throw Error("case");
  for(const x of [obj.a,obj.b]){
    if(!Array.isArray(x)||x.length!==12||x[0]!==0||x[11]!==32||
       !x.every((v,i)=>Number.isInteger(v)&&(!i||v>x[i-1])))throw Error("sites");
  }
  const rs=obj.case.endsWith("ALL")?[32,64,128]:[Number(obj.case.slice(1))];
  const rows=[],gaps=[];
  for(const distance of rs){
    nfGroups[obj.case[0]].forEach((model,i)=>{
      const a=nfInfo(obj.a,distance,model),b=nfInfo(obj.b,distance,model);
      const gap=i?nfAdvantage(b,a):nfAdvantage(a,b);
      gaps.push(gap);
      rows.push({distance,model,a:nfVariance(a),b:nfVariance(b),gap});
    });
  }
  return {ppm:Math.min(...gaps),gaps,rows};
}
if(typeof module!=="undefined")module.exports={assumptionCheck,nfInfo,nfVariance,nfModels};

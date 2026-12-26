"use strict";
// Browser and CI cross-check from raw, user-selected NFD files. No upload.
async function senfRead(files,hashes){
  const list=Array.from(files),ports=[];
  for(let p=0;p<32;p++){
    const name="near_field_circle"+p+".nfd",file=list.find(f=>f.name===name);
    if(!file||file.size>750000)throw Error("senfFiles");
    const buf=await file.arrayBuffer();
    const digest=Array.from(new Uint8Array(await crypto.subtle.digest("SHA-256",buf)),x=>x.toString(16).padStart(2,"0")).join("");
    if(digest!==hashes[name])throw Error("senfFiles");
    const lines=new TextDecoder().decode(buf).split("\n");
    const port=[];
    for(let j=0;j<421;j++){
      const row=lines[524+j*5].split(",").map(Number);
      if(row.length!==16||row[0]!==522+j*5||row[2]!==0)throw Error("senfFiles");
      const d=Math.hypot(row[1]-(63.5-p)*299792458/2e10,row[3]-0.001524);
      port.push({d,f:row.slice(4)});
    }
    ports.push(port);
  }
  return ports;
}
function senfCheck(obj,ports){
  const targets={F00:210,F15:262,F30:315,F45:367};
  const gcd=(x,y)=>y?gcd(y,x%y):x;
  if(obj?.task!=="senf-lobes-v1"||Object.keys(obj).sort().join()!=="amps,case,task"||
     typeof obj.case!=="string"||!Object.hasOwn(targets,obj.case)||
     !Array.isArray(obj.amps)||obj.amps.length!==32||
     !obj.amps.every(x=>Number.isInteger(x)&&x>=1&&x<=8)||obj.amps.reduce(gcd)!==1)throw Error("format");
  const k=targets[obj.case],wave=2*Math.PI*1e10/299792458,eps=8.854187817e-12,mu=1.256637061e-6;
  const scalar=[],senf=[];
  for(let j=0;j<421;j++){
    const terms=Array(12).fill(0);
    let re=0,im=0;
    for(let p=0;p<32;p++){
      const {d,f}=ports[p][j],amp=obj.amps[p],a=ports[p][k].d*wave;
      const c=amp*Math.cos(a),s=amp*Math.sin(a);
      re+=amp*Math.cos(a-wave*d)/d;
      im+=amp*Math.sin(a-wave*d)/d;
      for(let n=0;n<12;n+=2){
        terms[n]+=c*f[n]-s*f[n+1];
        terms[n+1]+=s*f[n]+c*f[n+1];
      }
    }
    scalar.push(re*re+im*im);
    senf.push(terms.reduce((sum,v,n)=>sum+(n<6?eps:mu)*v*v,0));
  }
  const peaks=[scalar,senf].map(curve=>{
    const top=Math.max(...curve),at=curve.indexOf(top);
    for(let j=0;j<curve.length;j++)curve[j]=Math.max(-50,10*Math.log10(curve[j]/top));
    return at;
  });
  let error=0,peak=null,value=0;
  for(let i=0;i<421;i++){
    if(Math.max(senf[i],scalar[i])>=-3)error=Math.max(error,Math.abs(senf[i]-scalar[i]));
    if(i===0||i===420||Math.abs(i-k)<28||senf[i]>-6||senf[i]<=senf[i-1]||senf[i]<senf[i+1])continue;
    if(Math.min(...senf.slice(i-1,i+2))< -30)continue;
    const between=senf.slice(Math.min(peaks[1],i),Math.max(peaks[1],i)+1);
    if(Math.min(...between)>senf[i]-3)continue;
    const gap=Math.floor(1000*Math.min(...[i-1,i,i+1].map(j=>senf[j]-scalar[j])));
    if(gap>value){value=gap;peak=i}
  }
  const main_ok=Math.max(k,...peaks)-Math.min(k,...peaks)<=2&&error<=0.75;
  const sectorGap=r=>peak===null||peak-r<0||peak+r>=421?null:
    Math.round((Math.max(...senf.slice(peak-r,peak+r+1))-Math.max(...scalar.slice(peak-r,peak+r+1)))*1000)/1000;
  return {value:main_ok?value:0,peak,peaks,main_ok,main_error_db:error,scalar,senf,
    sector_db:{"3":sectorGap(3),"5":sectorGap(5)}};
}

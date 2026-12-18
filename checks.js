"use strict";
function normalize(field, x){
  if(field==="sequence")return typeof x==="string" && /^[01]{451}$/.test(x) ? x : null;
  const end=field==="marks"?351:65535;
  if(!Array.isArray(x)||!x.length||!x.every(v=>Number.isInteger(v)&&v>=0&&v<=end)||
     new Set(x).size!==x.length)return null;
  if(field==="marks"&&(x.length!==27||!x.includes(0)))return null;
  return [...x].sort((a,b)=>a-b);
}
function readValues(field, raw){
  if(field==="sequence")return normalize(field,raw.replace(/\s/g,""));
  const a=raw.trim().split(/[\s,，]+/);
  return a.every(s=>/^\d{1,5}$/.test(s))?normalize(field,a.map(Number)):null;
}
function parseResearch(raw,task,field){
  if(new TextEncoder().encode(raw).length>4096)return null;
  let obj;
  try{obj=JSON.parse(raw.replace(/^\uFEFF/,""))}catch{return null}
  if(!obj||obj.task!==task||Object.keys(obj).length!==2||(raw.match(/:/g)||[]).length!==2)return null;
  if(field!=="sequence"&&!/\[\s*-?\d+(?:\s*,\s*-?\d+)*\s*\]/.test(raw))return null;
  return normalize(field,obj[field]);
}
function binary(x,n=16){return x.toString(2).padStart(n,"0")}
function keyOf(field,x){
  const variants=[];
  if(field==="marks")variants.push(x.join(),x.map(k=>x.at(-1)-k).reverse().join());
  if(field==="sequence"){
    for(const s of [x,[...x].reverse().join("")])for(const a of [0,1])for(const b of [0,1])
      variants.push(Array.from(s,(c,i)=>Number(c)^a^(i&b)).join(""));
  }
  if(field==="words"){
    for(const a of [x,x.map(w=>parseInt([...binary(w)].reverse().join(""),2))])for(const mask of [0,65535])
      variants.push(a.map(k=>k^mask).sort((a,b)=>a-b).join());
  }
  return variants.sort()[0];
}
function checkMarks(a){
  const value=a.at(-1), counts=Array(value+1).fill(0),holes=[];
  a.forEach((v,i)=>{for(let j=0;j<i;j++)counts[v-a[j]]++});
  for(let k=1;k<=value;k++)if(!counts[k])holes.push(k);
  return {value,counts,holes,valid:!holes.length};
}
function checkBits(bits){
  const n=bits.length, corr=[],x=Array.from(bits,k=>2*Number(k)-1);
  let value=0,peak=0;
  for(let k=1;k<n;k++){
    let c=0;
    for(let j=k;j<n;j++)c+=x[j]*x[j-k];
    value+=c*c;peak=Math.max(peak,Math.abs(c));corr.push(c);
  }
  return {value,corr,peak,merit:n*n/(2*value),valid:true};
}
function checkWords(a){
  const owners=new Int32Array(16384).fill(-1), crowded=new Set();
  let outputs=0, conflict=null;
  const drop=(x,k)=>((x>>(k+1))<<k)|(x&((1<<k)-1));
  for(const word of a){
    for(let hi=1;hi<16;hi++)for(let lo=0;lo<hi;lo++){
      const y=drop(drop(word,hi),lo);
      if(owners[y]<0){owners[y]=word;outputs++}
      else if(owners[y]!==word){
        crowded.add(y);
        if(!conflict)conflict={a:owners[y],b:word,out:binary(y,14)};
      }
    }
  }
  return {value:a.length,outputs,conflict,collisions:crowded.size,valid:!conflict};
}
const scoreResearch={marks:checkMarks,sequence:checkBits,words:checkWords};
if(typeof module!=="undefined")module.exports={readValues,parseResearch,keyOf,scoreResearch};

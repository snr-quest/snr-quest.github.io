"use strict";
// Same finite Fourier sums as the reference Python scorer. Python resolves rounding ties.
function evaluatePilots(p){
  const mu=q=>{
    let top=0;
    for(let d=1;d<=15;d++){
      let x=0,y=0;
      for(const k of q){
        let a=2*Math.PI*k*d/64;
        x+=Math.cos(a);y+=Math.sin(a);
      }
      top=Math.max(top,Math.hypot(x,y)/q.length);
    }
    return top;
  };
  const all=p.map(v=>mu(p.filter(k=>k!==v))),worst=Math.max(...all);
  return {cases:all,worst:+worst.toFixed(10),full:+mu(p).toFixed(10),lost:p.filter((v,i)=>Math.abs(all[i]-worst)<=1e-10)};
}
function parsePilots(txt){
  const vals=txt.trim().replace(/−/g,"-").split(/[,，\s]+/);
  if(vals.length!==8||!vals.every(s=>/^[+-]?\d{1,2}$/.test(s)))return null;
  const p=vals.map(Number).sort((a,b)=>a-b);
  return new Set(p).size===8&&p.every(v=>v!==0&&Math.abs(v)<=26)?p:null;
}

function validateFile(raw){
  const data=JSON.parse(raw);
  // Canonical local files contain only two property names. Reject duplicate keys,
  // unexpected fields and alternate JSON number formats before scoring.
  if(!data || typeof data!=="object" || data.task!=="pilot64-v1" ||
     Object.keys(data).length!==2 || (raw.match(/:/g)||[]).length!==2 ||
     !Array.isArray(data.pilots) || data.pilots.length!==8 ||
     !data.pilots.every(Number.isInteger) || !/\[\s*-?\d+(?:\s*,\s*-?\d+){7}\s*\]/.test(raw))return null;
  return parsePilots(data.pilots.join(","));
}
if(typeof module!=="undefined" && module.exports)module.exports={evaluatePilots,parsePilots,validateFile};

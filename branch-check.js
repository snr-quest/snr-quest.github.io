"use strict";
function descendants(x){
  const a=new Set(),drop=(w,i)=>((w>>(i+1))<<i)|(w&((1<<i)-1));
  for(let j=1;j<16;j++)for(let i=0;i<j;i++)a.add(drop(drop(x,j),i));
  return a;
}
function intersects(a,b){
  for(const y of a)if(b.has(y))return true;
  return false;
}
function inputs(data,row){
  const outer=new Set(data.outer),forbidden=new Set();
  for(const x of row.take)for(const y of descendants(x))forbidden.add(y);
  const remaining=data.words.filter(w=>!outer.has(w)&&!intersects(descendants(w),forbidden));
  if(remaining.length!==row.size)throw Error("scope");
  return {task:data.task,branch:row.id,fixed:data.frozen.concat(row.take),remaining,need:row.need};
}
function checkBranch(spec,raw){
  if(new TextEncoder().encode(raw).length>32768)throw Error("format");
  let o;
  try{o=JSON.parse(raw.replace(/^\uFEFF/,""))}catch{throw Error("format")}
  if(o?.task!==spec.task||o.branch!==spec.branch)throw Error("scope");
  if(!["cover","pack"].includes(o.kind)||Object.keys(o).length!==4||
     !Array.isArray(o.data)||!o.data.length||(raw.match(/:/g)||[]).length!==4||
     /[0-9][.eE]/.test(raw))throw Error("format");
  const pool=new Set(spec.remaining);
  function take(w){
    if(!pool.delete(w))throw Error("word");
    return descendants(w);
  }
  if(o.kind==="pack"){
    const used=new Set();
    for(const x of spec.fixed)for(const y of descendants(x))used.add(y);
    for(const x of o.data)for(const y of take(x)){
      if(used.has(y))throw Error("collision");
      used.add(y);
    }
  }else{
    for(const g of o.data){
      if(!Array.isArray(g)||g.length===0)throw Error("format");
      const earlier=[];
      for(const v of g){
        const ds=take(v);
        if(earlier.some(d=>!intersects(ds,d)))throw Error("group");
        earlier.push(ds);
      }
    }
    if(pool.size)throw Error("incomplete");
  }
  return {kind:o.kind,value:o.data.length};
}
if(typeof module!=="undefined")module.exports={inputs,checkBranch};

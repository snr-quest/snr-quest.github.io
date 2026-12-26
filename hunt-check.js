"use strict";
// The published taps have signed integer IQ. Only rotations by multiples of 90° are used.
function rotateIQ(x,y,k){
  if(k===1)return [-y,x];
  if(k===2)return [-x,-y];
  return k===3?[y,-x]:[x,y];
}
function field(taps,mask){
  return Array.from({length:49},(_,r)=>{
    let x=0,y=0;
    for(let j=0;j<49;j++){
      const a=Math.abs(r%7-j%7),b=Math.abs(Math.floor(r/7)-Math.floor(j/7));
      const v=Math.max(a,b),u=Math.min(a,b);
      const [re,im]=taps[v*(v+1)/2+u];
      const [dx,dy]=rotateIQ(re,im,+mask[j]);
      x+=dx;y+=dy;
    }
    return [x,y];
  });
}
function energy(values,mask){
  let x=0,y=0;
  values.forEach(([r,i],j)=>{
    const [a,b]=rotateIQ(r,i,+mask[j]);x+=a;y+=b;
  });
  return BigInt(x)**2n+BigInt(y)**2n;
}
function bestOutput(values){
  const phases=[];
  const dirs=values.map(([x,y],i)=>{
    if(!x&&!y)throw Error("tie");
    let k=0;
    while(x<=0||y<0){[x,y]=[-y,x];k++}
    phases.push(k);
    return {x:BigInt(x),y:BigInt(y),i};
  });
  const cross=(a,b)=>a.y*b.x-b.y*a.x;
  dirs.sort((a,b)=>Number(cross(a,b)));
  let top=-1n,winner=null;
  dirs.forEach((d,index)=>{
    if(index===0||cross(d,dirs[index-1])!==0n){
      const mask=phases.map(k=>(k-phases[0]+4)%4).join("");
      const power=energy(values,mask);
      if(power===top)winner=null;
      if(power>top){top=power;winner=mask}
    }
    phases[d.i]=(phases[d.i]+1)%4;
  });
  if(winner===null)throw Error("tie");
  return winner;
}
function checkWitness(data,layer,mask){
  if(typeof mask!=="string"||!/^0[0-3]{48}$/.test(mask)||!Number.isInteger(layer)||layer<2||layer>10)throw Error("mask");
  const fields=data.weights[layer].map(taps=>field(taps,mask));
  const a=bestOutput(fields[0]),b=bestOutput(fields[3]);
  const pairs=fields.map(f=>[energy(f,a),energy(f,b)]);
  const gaps=pairs.map(([x,y],j)=>j===0?x-y:y-x);
  const margin=gaps.reduce((x,y)=>x<y?x:y);
  const den=BigInt(49*data.scale)**2n;
  const ppm=Number((margin*1000000n-(margin<0n?den-1n:0n))/den);
  const delta=pairs[3].map((x,j)=>x-pairs[4][j]).map(x=>x<0n?-x:x);
  const drift=delta[0]>delta[1]?delta[0]:delta[1];
  const [gA,gB]=pairs[4],diff=gB-gA;
  return {layer,mask,a,b,ppm,stable:drift*1000000n<=BigInt(data.drift_ppm)*den,
    drift_ppm:Number((drift*1000000n+den-1n)/den),
    loss_ppm:gB>0n?Number((diff*1000000n-(diff<0n?gB-1n:0n))/gB):0,
    loss_db:gA>0n&&gB>0n?Math.round(10*Math.log10(Number(gB)/Number(gA))*1000)/1000:null,
    powers:pairs.map(row=>row.map(n=>Number(n)/Number(den)))};
}
if(typeof module!=="undefined")module.exports={checkWitness,field,energy,bestOutput};

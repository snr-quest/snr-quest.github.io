"use strict";
function response(n,w,t){
  let aa=0,bb=0,ae=0,bo=0;
  for(let j=0;j<n;j++){
    const k=2*Math.PI*(j-(n-1)/2)/n;
    const a=1+Math.cos(k*w),b=Math.sin(k*w);
    aa+=a*a; bb+=b*b;
    ae+=a*Math.cos(k*t); bo+=b*Math.sin(k*t);
  }
  return (ae*ae/aa+bo*bo/bb)/n;
}
function ceiling(n,w){
  const K=x=>Math.sin(Math.PI*x)/(n*Math.sin(Math.PI*x/n));
  const q=K(w);
  return 2*(1+q)**2/(3+4*q+K(2*w));
}
function render(){
  translate();
  const n=Number($("size").value),w=Number($("width").value)/100;
  const bound=ceiling(n,w);
  const f=Array.from({length:401},(_,i)=>response(n,w,w*(i/200-1)));
  const digits=w<0.25?5:2,pct=x=>(100*x).toFixed(digits)+"%";
  const low=Math.min(...f),high=Math.max(...f);
  const y=v=>205-174*(v-low)/(high-low);
  const label=(x,v,str,anchor)=>'<text x="'+x+'" y="'+v+'" text-anchor="'+anchor+'">'+str+'</text>';
  $("widthValue").textContent=w.toFixed(2);
  $("axes").innerHTML=[0,.5,1].map(r=>'<path d="M110 '+(205-174*r)+'h588" stroke="#cddbd7"/>'+label(100,211-174*r,pct(low+r*(high-low)),"end")).join("")+
    [-1,0,1].map(k=>label(404+294*k,240,(w*k).toFixed(2),"middle")).join("");
  $("curve").setAttribute("d",f.map((v,i)=>(i?"L":"M")+(110+588*i/400)+" "+y(v)).join(""));
  $("target").setAttribute("d","M110 "+y(bound)+"h588");
  $("hits").innerHTML=[0,200,400].map(i=>'<circle cx="'+(110+588*i/400)+'" cy="'+y(f[i])+'" r="6" fill="#006458" stroke="white" stroke-width="2"/>').join("");
  $("numbers").textContent=t("采样最低值 ","Sample minimum ")+pct(low)+"   ·   "+t("三点上界 ","Three-point bound ")+pct(bound);
}
$("size").onchange=render;
$("width").oninput=render;
render();

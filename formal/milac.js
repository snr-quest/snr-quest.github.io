"use strict";
// A wiring diagram only. No solver, sampling, rank estimate or proof status.
function miWiring(layout){
  const edges=[];
  for(let i=0;i<8;i++)for(let j=i+1;j<8;j++){
    const link=layout==="stem"?i<3:
      layout==="path"?j-i<=3:
      layout==="banana"&&(i<2?j>=2:(i<5)===(j<5));
    if(link)edges.push([i,j]);
  }
  const adjacent=Array.from({length:8},()=>[]);
  for(const [i,j] of edges){adjacent[i].push(j);adjacent[j].push(i)}
  return {edges,adjacent};
}
const miPorts=["R1","R2","A1","A2","A3","A4","A5","A6"];
let miLayout="stem",miSelected=0;
function renderIllustration(){
  const diagram=$("miDiagram"),choices=$("miChoices");
  const svg=(tag,attrs)=>{
    const el=document.createElementNS("http://www.w3.org/2000/svg",tag);
    for(const [key,value] of Object.entries(attrs))el.setAttribute(key,value);
    return el;
  };
  const loc={
    stem:[[45,46],[45,214],[116,130],[318,29],[383,72],[417,130],[383,188],[318,231]],
    path:miPorts.map((_,i)=>[32+56*i,130]),
    banana:[[228,38],[228,222],[34,130],[126,31],[126,229],[422,130],[330,31],[330,229]]
  }[miLayout];
  const info={
    stem:t("R1、R2 和 A1 都连到其余七个端口。三处布线最密集。",
           "R1, R2 and A1 each connect to every other port. Wiring concentrates at these three hubs."),
    path:t("按 R1、R2、A1…A6 排列。每个端口只和前后三位以内的端口相连。",
           "Order the ports R1, R2, A1…A6. Connect each port to its three nearest positions on either side, where available."),
    banana:t("左右各有三根天线组成三角形。两侧只共用 R1 和 R2，两个输入之间没有支路。",
             "Each side contains a triangle of antennas. Only R1 and R2 are shared. The RF ports have no direct link.")
  };
  const {edges,adjacent}=miWiring(miLayout);
  diagram.replaceChildren();
  diagram.setAttribute("aria-label",t("接线图，选择端口查看相邻端口","Wiring. Select a port to trace its neighbors"));
  choices.setAttribute("aria-label",t("选择接线方式","Choose wiring"));
  for(const b of choices.querySelectorAll("button")){
    b.setAttribute("aria-pressed",String(b.dataset.layout===miLayout));
    b.onclick=()=>{miLayout=b.dataset.layout;renderIllustration()};
  }
  const lines=edges.map(([i,j])=>{
    const [x,y]=loc[i],[u,v]=loc[j];
    let d="M"+x+" "+y;
    if(miLayout==="path"&&j-i>1){
      const h=j-i===2?17:269;
      d+=" C"+(x+8)+" "+h+" "+(u-8)+" "+h+" "+u+" "+v;
    }else d+=" L"+u+" "+v;
    const line=svg("path",{d,"aria-hidden":"true"});
    diagram.append(line);
    return line;
  });
  const ports=loc.map(([x,y],i)=>{
    const label=miPorts[i];
    const g=svg("g",{transform:"translate("+x+" "+y+")",class:i<2?"miRF":"miAntenna",
      role:"button",tabindex:"0","aria-label":label+" · "+adjacent[i].length+t(" 条支路"," couplings")});
    const txt=svg("text",{y:5,"text-anchor":"middle"});
    txt.textContent=label;
    g.append(svg("circle",{r:19}),txt);
    g.onclick=()=>select(i);
    g.onkeydown=e=>{
      if(e.key==="Enter"||e.key===" "){e.preventDefault();select(i)}
    };
    diagram.append(g);
    return g;
  });
  function select(idx){
    miSelected=idx;
    ports.forEach((g,k)=>g.setAttribute("aria-pressed",String(idx===k)));
    lines.forEach((line,k)=>line.classList.toggle("miTrace",edges[k].includes(idx)));
    $("miDegree").textContent=miPorts[idx]+" · "+adjacent[idx].length+t(" 条支路"," couplings");
    $("miNeighbors").textContent=adjacent[idx].map(j=>miPorts[j]).join("  ·  ");
  }
  $("miEdges").textContent=edges.length;
  $("miMax").textContent=Math.max(...adjacent.map(x=>x.length));
  $("miParts").textContent=edges.length+miPorts.length;
  $("miDescription").textContent=info[miLayout];
  select(miSelected);
}

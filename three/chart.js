function k3Response(n,x){
  const kernel=d=>Math.abs(d)<1e-12?1:Math.sin(Math.PI*d)/(n*Math.sin(Math.PI*d/n));
  const [a,b,c,d]=[1.5,.5,-.5,-1.5].map(delta=>kernel(x+delta));
  const q=1-1/(2*Math.cos(Math.PI/n)),p=(q+Math.sqrt(q*q+8))/4;
  const power=a*a+b*b+c*c+d*d;
  const retained=u=>power-((a-d+u*(c-b))**2+(1-u*u)*(b+c)**2)/4;
  return [retained(p),retained(1)];
}

function drawBeams(){
  const n=Number($("n").value);
  const curves=Array.from({length:3001},(_,i)=>k3Response(n,(i-1500)/1000));
  const dip=curves.reduce((k,v,i)=>v[1]<curves[k][1]?i:k,0);
  const pct=v=>(100*v).toFixed(2)+"%";
  const x=i=>76+i*.2,y=v=>218-(v-.70)*640;
  const dot=(i,v,r,color)=>'<circle cx="'+x(i)+'" cy="'+y(v)+'" r="'+r+'" fill="'+color+'" stroke="white" stroke-width="2"/>';
  function label(i,j,str,side){
    return '<text x="'+i+'" y="'+j+'" text-anchor="'+side+'">'+str+'</text>';
  }
  const hits=[0,1000,2000,3000];
  $("marks").innerHTML=[70,75,80,90,100].map(a=>'<path d="M76 '+y(a/100)+'h600" stroke="'+(a===75?"#73968c":"#dce7e3")+'"/>'+label(66,y(a/100)+6,a+"%","end")).join("")+
    [...hits,1500].map(i=>label(x(i),249,(i-1500)/1000,"middle")).join("");
  ["phase","plain"].forEach((id,j)=>{
    $(id).setAttribute("d",curves.map((v,i)=>(i?"L":"M")+x(i).toFixed(1)+" "+y(v[j]).toFixed(3)).join(""));
  });
  $("dots").innerHTML=hits.map(i=>dot(i,.75,7,"#193b38")).join("");
  $("dip").textContent=t("相邻相加的采样最低值 ","Adjacent sums · sample minimum ")+pct(curves[dip][1]);
  function update(){
    const i=Number($("offset").value)+1500,[a,b]=curves[i];
    $("cursor").innerHTML='<path d="M'+x(i)+' 18v200" stroke="#425e64" stroke-dasharray="3 3"/>'+dot(i,a,7,"#006458")+dot(i,b,5,"#b74717");
    $("values").textContent="t = "+((i-1500)/1000).toFixed(3)+" · "+t("相位构造 ","Phase design ")+pct(a)+" · "+t("相邻相加 ","Adjacent sums ")+pct(b);
  }
  $("offset").oninput=update;
  $("weak").onclick=()=>{$("offset").value=-Math.abs(dip-1500);update()};
  update();
}
function showBounds(){
  const row=DATA.bounds.find(r=>r.N===$("caseN").value && r.w===$("caseW").value);
  for(const k of ["lower","upper","gap"])$(k).textContent=row[k];
  const [u,v]=row.inner_tangent.split("/").map(Number);
  const b=(Number(row.N)/Math.PI*Math.atan(u/v)).toFixed(6);
  $("witness").textContent=t("四点位置约为 ","Approximate locations ")+ "±"+row.w+t("、±",", ±")+b+" · "+t("最优保留率约 ","Optimal retention ≈ ")+(100*Number(row.lower)).toFixed(6)+"%";
}
function render(){
  translate();
  drawBeams();
  showBounds();
}
for(const key of ["N","w"]){
  const el=$(key==="N"?"caseN":"caseW");
  for(const value of new Set(DATA.bounds.map(r=>r[key])))el.add(new Option(value,value));
  el.value=key==="N"?"32":"1.4";
  el.onchange=showBounds;
}
$("n").onchange=drawBeams;
render();

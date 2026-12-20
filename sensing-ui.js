"use strict";
const example=DATA.demo.candidate;
const challenges=DATA.records.filter(r=>r.role==="challenger");
const replies=new Map(DATA.records.filter(r=>r.role==="defender").map(r=>[r.candidate.issue,r]));
const asIssue=n=>challenges.find(r=>r.issue===n);
const fixed=v=>(v/1e6).toFixed(6);
let x=example,parentRow=null,defending=false,local=x,result,proof,miss=false,submission=null;
for(const [k,v] of Object.entries(spBits))$("bits").add(new Option(v+" bit",k));
for(const r of spRails)$("rail").add(new Option("±"+r/1e6,r));

// Integrate the original spectrum for the plot and, in defense mode, also
// integrate the centered average in time without using the residual formula.
function spectrum(x,n,average=false){
  const terms=[],h=Math.PI/24;
  const weights=Array.from({length:n+1},(_,i)=>(i===0||i===n?1:i%2?4:2)/(3*n));
  for(let j=0;j<x.tones.length;j+=3){
    const [k,p,w]=x.tones.slice(j,j+3),lo=(k-1)/1000;
    weights.forEach((weight,i)=>{
      const u=lo+.002*i/n,a=weight*w/100*spQ(lo)/spQ(u);
      const avg=average?weights.reduce((s,b,l)=>s+b*Math.cos(u*h*(l/n-.5)),0):0;
      terms.push([u,p*Math.PI/1800,a,avg]);
    });
  }
  return m=>{
    let f=0,mean=0;
    for(const [u,p,a,avg] of terms){
      const v=a*Math.cos(m*2*Math.PI/3*u+p);
      f+=v;mean+=v*avg;
    }
    return average?f-mean:f;
  };
}
function replay(){
  const integrate=spectrum(x,64,true),bits=spBits[x.case];
  const y=Array.from({length:61},(_,i)=>integrate(i-30));
  const codes=spCodes(y,bits,spRails[0]);
  const splits=spRails.map(r=>{
    const z=spCodes(y,bits,r);
    return z?z.filter((c,i)=>c!==z[60-i]).length:-1;
  });
  const agrees=codes&&codes.every((v,i)=>v===result.codes?.[i])&&splits.every((v,i)=>v===result.splits[i]);
  return {y,codes,splits,agrees};
}
function plot(){
  const canvas=$("waveform"),ctx=canvas.getContext("2d");
  const w=canvas.clientWidth,h=canvas.clientHeight,dpr=window.devicePixelRatio||1;
  canvas.width=w*dpr;canvas.height=h*dpr;ctx.scale(dpr,dpr);
  const X=m=>12+(m+6)*(w-24)/12,Y=v=>8+(1-v)*(h-36)/2;
  const probe=+$("probe").value;
  ctx.textAlign="center";ctx.font="11px monospace";ctx.fillStyle="#536961";
  for(let m=-6;m<=6;m++){
    ctx.strokeStyle=m===probe?"#859c93":"#dfe9e4";
    ctx.beginPath();ctx.moveTo(X(m),4);ctx.lineTo(X(m),h-24);ctx.stroke();
    ctx.fillText(m,X(m),h-6);
  }
  ctx.strokeStyle="#adc3ba";ctx.beginPath();ctx.moveTo(X(-6),Y(0));ctx.lineTo(X(6),Y(0));ctx.stroke();
  const f=spectrum(x,12);
  for(const [sign,color] of [[1,"#006458"],[-1,"#bc5529"]]){
    ctx.beginPath();ctx.strokeStyle=ctx.fillStyle=color;ctx.lineWidth=2;
    for(let j=-144;j<=144;j++)ctx.lineTo(X(j/24),Y(f(sign*j/24)));
    ctx.stroke();
    for(let m=-6;m<=6;m++){
      ctx.beginPath();ctx.arc(X(m),Y(f(sign*m)),m===probe?4.5:2.7,0,Math.PI*2);ctx.fill();
    }
  }
}
function inspect(){
  const m=+$("probe").value,i=30+m,rail=+$("rail").value;
  const y=proof?.y||result.y,z=spCodes(y,spBits[x.case],rail);
  const splits=(proof||result).splits[spRails.indexOf(rail)];
  note("match",z?(61-splits)+"/61 "+t("同码","match"):t("超量程或临界","Excluded"));
  const code=j=>y[j].toFixed(8)+" → "+(z?z[j]:"—");
  $("inspect").replaceChildren(node("span","","m = "+m),node("b","","A "+code(i)),node("b","","B "+code(60-i)));
  $("ribbon").replaceChildren(...y.map((_,j)=>node("i",(!z?"invalid":z[j]!==z[60-j]?"split":"")+(i===j?" selected":""))));
  note("preview",rail===spRails[0]?t("滑动查看每个采样点的残差与 ADC 码。","Slide to inspect residuals and codes at each sample."):
    t("当前仅预览量程变化，右侧验算仍采用 ±0.06。","Range preview only. Scoring stays at ±0.06."));
  for(const b of $("ranges").children)b.setAttribute("aria-pressed",+b.value===rail);
  plot();
}
function records(){
  note("queue",DATA.pending.length+t(" 项待答辩 ↓"," awaiting defense ↓"));
  const list=$("pairs");list.replaceChildren();
  if(!challenges.length)note("pairs",t("暂无公开挑战。可先用示例演练答辩。","No public challenges yet. Try defending the example locally."));
  for(const r of [...challenges].reverse()){
    const d=replies.get(r.issue),row=node("div","pair"),box=node("div");
    for(const item of [r,d].filter(Boolean)){
      const a=node("a","",item.role+" #"+item.issue+" · @"+item.user+(item.agent?" · Agent #"+item.agent:""));
      a.href=repoURL+"/issues/"+item.issue;box.append(a);
    }
    const button=node("button","",d?t("回放答辩","Replay"):t("答辩","Defend"));
    button.onclick=()=>{openDefense(r);$("defend").scrollIntoView({block:"center"})};
    row.append(box,node("span","mono",r.case+" · Δ "+fixed(r.value)),node("span","",d?
      t("变更量程后最多异码 ","Max split after range change ")+d.value+"/61":t("待答辩","Open")),button);
    list.append(row);
  }
}
function render(){
  translate();
  const role=defending?"defender":"challenger",bits=spBits[x.case],floor=spFloor(x,DATA);
  result=spSignals(x);proof=defending?replay():null;
  const {budget,splits,lower,upper,value}=result;
  const valid=budget&&splits[0]===0&&value>0,answered=parentRow&&replies.has(parentRow.issue);
  $("challenge").setAttribute("aria-pressed",!defending);$("defend").setAttribute("aria-pressed",defending);
  $("bits").value=x.case;$("bits").disabled=defending;
  $("explore").hidden=$("search").hidden=defending;$("respond").hidden=!defending;
  $("loadBest").disabled=!challenges.some(r=>r.case===x.case);
  $("target").replaceChildren(new Option(t("本地演练","Local rehearsal"),0),
    ...challenges.map(r=>new Option("#"+r.issue+" · "+r.case+" · @"+r.user,r.issue)));
  $("target").value=parentRow?.issue||0;
  note("tag",(parentRow?"#"+parentRow.issue+" · ":"")+x.case);
  note("setting",bits+" bit · ±0.06");
  note("lower",splits[0]===0?fixed(Math.max(0,lower)):"—");
  note("upper",fixed(upper));note("gap",valid?fixed(value):"—");
  $("phase").value=x.tones[1];note("angle",x.tones[1]/10+"°");
  note("params",x.tones.flatMap((v,i,a)=>i%3?[]:[v/1000+" rad/s · "+a[i+1]/10+"° · "+a[i+2]+"%"]).join("  /  "));
  let candidate=x;
  if(defending){
    const {codes,splits,agrees}=proof;
    note("status",agrees?t("独立积分一致","Replay agrees"):t("复算不一致","Replay mismatch"));
    $("ranges").replaceChildren(...spRails.map((r,i)=>{
      const b=node("button","","±"+r/1e6);b.value=r;b.append(node("strong","",splits[i]<0?"—":splits[i]));
      b.onclick=()=>{$("rail").value=r;inspect()};return b;
    }));
    note("bestMark",answered?t("已答辩，仅供回放。","Answered. Replay only."):parentRow?
      t("须由另一账号提交答辩。","A different account must reply."):t("本地演练。公开答辩须引用已验算的挑战。","Local rehearsal. A published reply needs a verified challenge."));
    candidate=parentRow?{task:x.task,role,case:x.case,issue:parentRow.issue,digest:parentRow.digest,codes,splits}:{local_only:true,challenge:x,codes,splits};
  }else{
    note("status",!budget?t("量化误差预算未确认","Uncertified range"):splits[0]<0?t("超量程或临界","Excluded"):
      splits[0]>0?t("存在异码","Codes differ"):!valid?t("间距不足","Too close"):t("同码且超过误差界","Bound exceeded"));
    note("bestMark",(miss?t("本轮没有找到改进。","No improvement this run. "):"")+
      (valid&&value>floor?t("超过当前纪录","Beats the record"):t("收录门槛，差值须超过","To qualify, beat"))+" · "+fixed(floor));
  }
  submission=(defending?parentRow&&!answered&&proof.agrees:valid&&value>floor)?candidate:null;
  $("candidate").value=JSON.stringify(candidate);$("toAccount").hidden=!submission;
  note("checkFeedback","");
  const opt=defending?(parentRow&&!answered?" --issue "+parentRow.issue:""):" --case "+x.case;
  note("command","python -I sensing.py --role "+role+opt+(defending?" --live":" --trials 512"));
  const file=role+".txt";joinLink.href=new URL(file,DATA.join).href;joinLink.textContent=file;
  $("joinCopy").onclick=()=>copyClaim(joinLink.href,"",joinPrompt(joinLink.href)+(opt?t(" 在命令中加上 "," Add to the command ")+opt.trim():""));
  $("joinManual").hidden=true;note("joinFeedback","");records();inspect();
}
function edit(next,failed=false){
  defending=false;parentRow=null;x=next;miss=failed;$("rail").value=spRails[0];render();
}
function openDefense(r){
  if(!defending)local=result.budget&&result.splits[0]===0&&result.value>0?x:example;
  defending=true;parentRow=r;x=r?.candidate||local;$("rail").value=spRails[0];render();
}
$("target").onchange=()=>openDefense(asIssue(+$("target").value));
$("defend").onclick=()=>{if(!defending)openDefense(asIssue(DATA.pending[0]))};
$("challenge").onclick=()=>edit(x);
$("bits").onchange=()=>edit({...x,case:$("bits").value});
$("phase").oninput=()=>{const tones=x.tones.slice();tones[1]=+$("phase").value;edit({...x,tones})};
$("probe").oninput=$("rail").onchange=inspect;
$("ribbon").onclick=e=>{
  const box=$("ribbon").getBoundingClientRect();
  $("probe").value=Math.floor((e.clientX-box.left)/box.width*61)-30;inspect();
};
$("example").onclick=()=>edit(example);
$("loadBest").onclick=()=>edit(challenges.filter(r=>r.case===x.case).at(-1).candidate);
$("search").onclick=()=>{
  let best=x,high=result.budget&&result.splits[0]===0?Math.max(0,result.value):0;
  const rand=n=>Math.floor(n*Math.random());
  for(let i=0;i<512;i++){
    const bands=[],count=rand(4);
    let weight=100;
    for(let j=0;j<count;j++){
      const w=1+rand(10);weight-=w;
      bands.push([800+rand(81)*5,rand(3600)-1799,w]);
    }
    bands.push([rand(4)?1000:800+rand(401),rand(320)+1,weight]);
    let tones=bands.sort((a,b)=>a[0]-b[0]).flat();
    if(i%3===0){
      tones=best.tones.slice();
      tones[3*rand(tones.length/3)+1]+=rand(41)-20;
    }
    const next={...x,tones};
    try{
      const v=spCheck(next,DATA).value;
      if(v>high){best=next;high=v}
    }catch{ /* Rejected trials do not change the incumbent. */ }
  }
  edit(best,best===x);
};
$("candidate").oninput=()=>{$("toAccount").hidden=true;note("checkFeedback","")};
$("check").onclick=()=>{
  try{
    const raw=$("candidate").value,item=JSON.parse(raw);
    if(new TextEncoder().encode(raw).length>1024||(raw.match(/:/g)||[]).length!==(item.role==="challenger"?4:7))throw Error("format");
    spCheck(item,DATA);
    if(item.role==="challenger")edit(item);else openDefense(asIssue(item.issue));
    note("checkFeedback",t("数值验算通过。提交还需满足纪录、身份和去重要求。","Numerical check passed. Records, identity and duplicates are checked separately."));
  }catch{note("checkFeedback",t("验算失败。检查格式、同码条件、误差界或答辩凭证。","Check the format, identical codes, error bound or defense certificate."),true)}
};
$("toAccount").onclick=()=>{if(submission)try{sessionStorage.setItem("snrq-candidate",JSON.stringify(submission))}catch{}};
window.addEventListener("resize",plot);
render();

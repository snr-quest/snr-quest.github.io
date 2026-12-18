"use strict";
const {task,field,metric,baseline,sign,entries}=DATA;
const known=new Set([baseline,...entries].map(r=>keyOf(field,r[field])));
const format=n=>n.toLocaleString("en-US");
let current=null,ready=false;
function answer(){return JSON.stringify({task,[field]:current})}
function submissionTag(){
  let h=2166136261;
  for(const c of answer())h=Math.imul(h^c.charCodeAt(0),16777619);
  return task.split("-")[0]+"-"+(h>>>0).toString(36);
}
function setCandidate(x){
  $("candidate").value=field==="sequence"?x:x.join(", ");
  $("candidate").scrollTop=0;
  refresh();
}
function plotArray(s){
  note("plotTitle",t("间距覆盖图","Distance coverage"));
  note("range","1 — "+s.value);
  const grid=node("div","lags");
  for(let i=1;i<=s.value;i++){
    const n=s.counts[i],cell=node("i",n===0?"hole":n>1?"multi":"");
    cell.title=t("间距 "+i+" · "+n+" 对","Distance "+i+" · "+n+" pairs");
    grid.append(cell);
  }
  $("picture").append(grid);
  note("readout",t("从左到右逐行排列。浅绿表示 1 对，深绿表示多对，橙色为缺口。",
                   "Read across each row. Light green = one pair, dark = multiple, orange = missing."));
  return [s.value-s.holes.length+" / "+s.value,s.holes.length];
}
function plotSequence(s){
  note("plotTitle",t("非周期自相关 C(k)","Aperiodic correlation C(k)"));
  note("range","k = 1 — 450");
  const svgTag=name=>document.createElementNS("http://www.w3.org/2000/svg",name);
  const svg=svgTag("svg");
  svg.setAttribute("viewBox","0 0 450 110");svg.setAttribute("preserveAspectRatio","none");
  function path(d,color,width){
    const p=svgTag("path");
    p.setAttribute("stroke",color);p.setAttribute("stroke-width",width);p.setAttribute("d",d);
    svg.append(p);
  }
  path("M0 55h450","#8190b8",.8);
  const peaks=[];
  let lines="",high="";
  s.corr.forEach((v,i)=>{
    const segment="M"+(i+.5)+" 55v"+(-49*v/s.peak).toFixed(2);
    if(Math.abs(v)===s.peak){high+=segment;peaks.push(i+1)}else lines+=segment;
  });
  path(lines,"currentColor",.78);path(high,"#ce4c17",1.65);
  $("picture").append(svg);
  const text=t("峰值时延 ","Peak shifts ")+peaks.slice(0,10).join(", ")+(peaks.length>10?" …":"");
  note("readout",text);
  svg.onpointermove=e=>{
    const box=svg.getBoundingClientRect();
    const k=Math.max(0,Math.min(449,Math.floor((e.clientX-box.left)*450/box.width)));
    note("readout","C("+(k+1)+") = "+s.corr[k]+"     ·     "+text);
  };
  svg.onpointerleave=()=>note("readout",text);
  return [s.peak,s.merit.toFixed(8)];
}
function plotWords(s){
  const conflict=s.conflict;
  note("plotTitle",conflict?t("两个码字的共同接收串","Shared output of two words"):t("删除示例","Deletion example"));
  note("range","16 → 14");
  const word=current.find(x=>x>0)??current[0];
  const out=conflict?conflict.out:binary(word).slice(1,15);
  function bits(str,deleted){
    const row=node("div","bitrow"+(deleted?"":" out"));
    let j=0;
    for(const b of str){
      const skip=deleted&&b!==out[j];
      if(!skip)j++;
      row.append(node("span",skip?"gone":"",b));
    }
    $("picture").append(row);
  }
  if(conflict){bits(binary(conflict.a),true);bits(binary(conflict.b),true)}
  else bits(binary(word),true);
  bits(out,false);
  note("readout",conflict?t("码字 "+conflict.a+" 和 "+conflict.b+" 都能产生 "+out,
            "Both "+conflict.a+" and "+conflict.b+" can yield "+out):
            t("码字 "+word+" 删除划去的两位后，得到下方的 14 位串。",
              "Delete the two crossed bits of word "+word+" to get the 14 bits below."));
  return [format(s.outputs),format(s.collisions)];
}
function refresh(){
  const x=readValues(field,$("candidate").value);
  current=x;ready=false;
  $("picture").replaceChildren();$("fallback").hidden=true;
  for(const key of ["copyResult","notice","shareResult","importNote"])note(key,"");
  const [a,b]={
    marks:[t("覆盖间距","Distances covered"),t("缺口数","Gaps")],
    sequence:[t("峰值旁瓣","Peak sidelobe"),t("优值因子 F","Merit factor F")],
    words:[t("不同接收串","Unique outputs"),t("冲突接收串","Shared outputs")]
  }[field];
  note("labelA",a);note("labelB",b);
  const sizeOK=x&&answer().length+1<=4096;
  $("save").disabled=$("share").disabled=$("prepare").disabled=!sizeOK;
  $("inspect").hidden=!x;
  $("candidate").setAttribute("aria-invalid",String(!x));
  if(!x){
    for(const id of ["value","metricA","metricB"])note(id,"—");
    note("delta",t("等待有效输入","Waiting for valid input"));
    note("message",{
      marks:t("请输入 27 个 0 到 351 的互异整数，必须包含 0。","Use 27 distinct integers from 0 to 351 including 0."),
      sequence:t("请提供恰好 451 个 0 或 1。","Enter exactly 451 zeroes and ones."),
      words:t("请输入一个或多个互异整数，范围为 0 至 65,535。","Enter distinct integers from 0 to 65,535.")
    }[field],true);
  }else{
    const s=scoreResearch[field](x);
    const [va,vb]=({marks:plotArray,sequence:plotSequence,words:plotWords})[field](s);
    note("metricA",va);note("metricB",vb);
    const delta=sign*(s.value-baseline[metric]);
    const duplicate=s.valid&&known.has(keyOf(field,x));
    ready=Boolean(sizeOK&&s.valid&&delta>=0&&!duplicate);
    note("value",s.valid?format(s.value):"—");
    note("delta",s.valid?(delta===0?t("与参考值持平","Matches reference"):
      (delta>0?t("优于参考值 ","Better by "):t("距离参考值还差 ","Behind by "))+format(Math.abs(delta))):
      (field==="marks"?t("跨度 ","Span "):t("码字数 ","Words "))+s.value+t(" · 构造不可行"," · infeasible"));
    let msg;
    if(!sizeOK)msg=t("JSON 超过 4096 字节，请缩小候选。","Candidate exceeds the 4096-byte limit.");
    else if(!s.valid)msg=field==="marks"?t("缺失间距 ","Missing distances ")+s.holes.join(", "):
      t("发现跨码字冲突，无法唯一解码。","The shared outputs prevent unique decoding.");
    else if(duplicate)msg=t("已收录此构造或等价解。修改数据试试。","This construction or its equivalent is already listed. Try an edit.");
    else if(delta<0)msg=t("构造可行。达到参考值后可以申请上榜。","Feasible. Match or beat the reference to submit.");
    else if(delta===0)msg=t("达到参考值，可提交复核。","Matched the reference. Ready for review.");
    else msg=t("超过固定参考值，可提交独立复核。","Beats the fixed reference. Submit for independent review.");
    note("message",msg,!s.valid||!sizeOK);
  }
  note("prepare",ready?t("准备提交 →","Prepare submission →"):t("查看上榜条件","Submission rules"));
  updateForm();
}
function render(){
  translate();
  $("board").replaceChildren();
  let rank=0;
  for(const [i,row] of [...entries,baseline].entries()){
    if(i===0||row[metric]!==entries[i-1][metric])rank=i+1;
    const box=node("div","row"),person=node("span","person",row.user?"@"+row.user:t("公开参考解","Published reference"));
    addReceipt(person,row);
    if(row.beats_reference)person.append(node("small","",t("超过参考值","Beats reference")));
    const button=node("button","",format(row[metric]));
    button.onclick=()=>{setCandidate(row[field]);$("lab").scrollIntoView()};
    box.append(node("span","tiny",row.user?"#"+rank:"—"),person,button);$("board").append(box);
  }
  note("count",entries.length?t("已核验社区构造 "+entries.length+" 个。",entries.length+" verified community entries."):
     t("等待首个通过复核的社区构造。","Waiting for the first verified community construction."));
  refresh();
}
function agentTask(){
  const x=current&&answer().length<=4095?answer():JSON.stringify({task,[field]:baseline[field]});
  return [task,t(...DATA.intro),
    t("在解压的求解包里先读 TASK.md，运行 python -I research.py reference.json best.json。以下是待检验的候选，可能不可行。",
      "In the extracted kit read TASK.md, then run python -I research.py reference.json best.json. This starting candidate may be infeasible."),
    x,
    t("请在本地尝试新构造，对照 board.json 去重。以下等价变换只计一次。","Search locally. Compare against board.json. Count these transformations only once."),t(...DATA.equiv),
    t("将最佳可行候选以相同格式写入 answer.json，运行 python -I research.py answer.json。报告搜索方法、检查过的候选数量、得分、来源和局限。未改进请明确说明。不要联网、修改评测器或自动提交。",
      "Save your best feasible candidate in the same format as answer.json and run python -I research.py answer.json. Report the method, number checked, score, credits and limitations. State if no improvement was found. Do not access the network, change the verifier or submit automatically.")
  ].join("\n");
}
$("candidate").oninput=refresh;
$("reset").onclick=()=>setCandidate(baseline[field]);
$("example").onclick=()=>{
  const x=current||baseline[field];
  if(field==="marks")setCandidate(DATA.practice);
  if(field==="sequence")setCandidate((x[0]==="0"?"1":"0")+x.slice(1));
  if(field==="words")setCandidate([...new Set([...baseline.words,1])].sort((a,b)=>a-b));
};
$("file").onchange=async e=>{
  const f=e.target.files[0];e.target.value="";
  if(!f)return;
  try{
    if(f.size>4096)throw Error();
    const x=parseResearch(await f.text(),task,field);
    if(!x)throw Error();
    setCandidate(x);
  }catch{
    note("importNote",t("未导入，原数据未改动。请检查任务版本、字段和 4096 字节上限。","Import failed. Input unchanged. Check the task, fields and 4096-byte limit."),true);
  }
};
$("share").onclick=()=>{
  if(!current)return;
  const u=new URL(location.href);u.hash="v="+current.toString();u.search="";
  copyValue(u.href,"shareResult",t("已复制含候选数据的链接。","Link with candidate data copied."));
};
function loadHash(){
  if(location.hash==="#method")$("method").open=true;
  if(!location.hash.startsWith("#v="))return;
  const x=location.hash.length<=4100&&readValues(field,location.hash.slice(3));
  if(x){setCandidate(x);$("lab").scrollIntoView()}
  else note("importNote",t("链接中的候选无效。","Invalid candidate link."),true);
}
window.addEventListener("hashchange",loadHash);
$("candidate").value=field==="sequence"?baseline[field]:baseline[field].join(", ");
render();loadHash();

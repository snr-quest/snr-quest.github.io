"use strict";
const $ = id=>document.getElementById(id);
const fmt = x=>x.toFixed(10);
const initial = DATA.baseline;
const repoURL = DATA.repo ? "https://github.com/"+DATA.repo : "";
const online = Boolean(repoURL) && location.protocol!=="file:";
const best = DATA.entries[0] || initial;
let en = !/^zh/i.test(navigator.language);
let current = null, move = null, ready = false;
const t = (zh,english)=>en ? english : zh;
function node(tag, name, label=null) {
  const el=document.createElement(tag);
  if(name) el.className=name;
  if(label!==null) el.textContent=label;
  return el;
}
function note(id, text, bad=false) {
  $(id).textContent=text;
  $(id).classList.toggle("bad",bad);
}
function plot(p,lost) {
  $("plot").replaceChildren();
  const hint=t("先点一根彩色导频，再点空位移动。也可以直接改数字。",
               "Select a colored pilot and then an empty slot, or edit the numbers.");
  note("plotHint",move===null?hint:t("已选 "+move+"，点击空位移动，再点一次取消。","Moving "+move+". Select a new slot or click again to cancel."));
  for(let k=-26;k<=26;k++){
    if(k===0){$("plot").append(node("span","dc"));continue}
    const selected=p.includes(k), isWorst=lost.includes(k);
    const b=node("button",selected?"on":"");
    b.type="button";
    b.classList.toggle("loss",isWorst);
    b.classList.toggle("active",move===k);
    b.title=t("子载波 ","Subcarrier ")+k+(selected?t(" · 已选"," · selected"):"")+(isWorst?t(" · 最不利"," · worst loss"):"");
    b.setAttribute("aria-label",b.title);
    b.setAttribute("aria-pressed",String(move===k));
    b.disabled=!current;
    b.tabIndex=-1; // Keyboard users can enter every layout in the labelled field.
    b.onclick=()=>{
      if(!current)return;
      if(selected){move=move===k?null:k;plot(p,lost)}
      else if(move!==null)setPilots(p.map(x=>x===move?k:x));
      else note("plotHint",t("请先选择一根彩色导频。","Select a colored pilot first."));
    };
    $("plot").append(b);
  }
}
function drawBars(p,s){
  $("bars").replaceChildren();
  p.forEach((k,i)=>{
    const item=node("div","case");
    const track=node("div","track");
    const fill=node("div",s.lost.includes(k)?"fill max":"fill");
    fill.style.width=(s.cases[i]*100)+"%";
    track.append(fill);
    item.append(node("span","",k),track,node("span","",fmt(s.cases[i])));
    $("bars").append(item);
  });
}
function setPilots(p){
  $("tones").value=[...p].sort((a,b)=>a-b).join(", ");
  refresh();
}
function answer(){return JSON.stringify({task:DATA.task,pilots:current})}
function refresh(){
  const p=parsePilots($("tones").value);
  current=p; move=null; ready=false;
  $("save").disabled=$("share").disabled=$("prepare").disabled=!p;
  $("details").hidden=!p;
  $("tones").setAttribute("aria-invalid",String(!p));
  $("base").textContent=fmt(initial.mu_worst);
  $("fallback").hidden=true;
  for(const id of ["notice","copyResult","shareResult"])note(id,"");
  if(!p){
    plot([],[]);
    for(const id of ["worst","lost","full"])note(id,"—");
    note("delta",t("等待有效输入","Waiting for valid input"));
    note("message",t("请输入 8 个互不相同的非零整数，范围为 −26 至 26。","Enter 8 distinct nonzero integers from −26 to 26."),true);
  }else{
    const s=evaluatePilots(p);
    plot(p,s.lost); drawBars(p,s);
    note("worst",fmt(s.worst)); note("full",fmt(s.full)); note("lost",s.lost.join(", "));
    const diff=initial.mu_worst-s.worst;
    note("delta",diff===0?t("与起点持平","Same score as baseline"):
      (diff>0?t("比起点降低 ","Lower by "):t("比起点升高 ","Higher by "))+Math.abs(diff).toFixed(6));
    const duplicate=DATA.entries.some(r=>r.pilots.join()===p.join());
    ready=!duplicate&&s.worst<=0.5411472162;
    const message=duplicate?t("这组布局已公开，尝试进一步改进。","Already published. Try improving this layout."):
      ready?(s.full<=0.3816849984?t("主目标和附加目标均已达成。","Main and bonus targets met."):
      t("已达成主目标。试试降低完整接收时的相关性。","Main target met. Try reducing full-set correlation.")):
      t("目标 ≤ 0.5411472162。修改上方数字即可重新计算。","Target ≤ 0.5411472162. Edit the numbers to recalculate.");
    note("message",message);
  }
  updateForm();
}
function updateForm(){
  $("form").hidden=!ready;
  note("eligibility",$("message").textContent);
  $("answer").value=ready?answer():"";
  const name=$("login").value.trim().toLowerCase();
  const ok=/^[a-z0-9](?:[a-z0-9-]{0,37}[a-z0-9])?$/.test(name)&&!name.includes("--");
  const tag=current?current.map(k=>(k+26).toString(36).padStart(2,"0")).join(""):"";
  const file=name+"_"+tag+".json";
  note("fileName",ok?"submissions/"+file:t("输入 GitHub 用户名生成文件名。","Enter your GitHub username to generate the filename."));
  $("newFile").hidden=!ok||!ready||!repoURL;
  if(ok && ready && repoURL){
    $("newFile").href=repoURL+"/new/main/submissions?filename="+encodeURIComponent(file);
  }else $("newFile").removeAttribute("href");
}
function renderBoard(){
  $("board").replaceChildren();
  let rank=0;
  for(const item of [...DATA.entries,initial]){
    const row=node("div","row");
    const label=item.example?t("项目示例","Project example"):item.user?"@"+item.user:t("公开起点","Baseline");
    const person=node("span","person",label);
    const rankText=item.user&&!item.example?"#"+(++rank):"—";
    const badge=item.example?"6 → 23":item.bonus?t("双达标","Bonus"):"";
    if(badge)person.append(node("small","",badge));
    const button=node("button","",fmt(item.mu_worst));
    button.title=t("载入导频位置","Load pilot positions");
    button.onclick=()=>{setPilots(item.pilots);$("lab").scrollIntoView();$("tones").focus({preventScroll:true})};
    row.append(node("span","tiny",rankText),person,button);
    $("board").append(row);
  }
  note("count",rank?t("已有 "+rank+" 组社区布局通过复核。",rank+" community layouts verified."):
                    t("等待首个社区提交。项目示例不计名次。","Waiting for the first community entry. Examples are unranked."));
}
function render(){
  document.documentElement.lang=en?"en":"zh-CN";
  document.querySelectorAll("[data-en]").forEach(el=>{
    if(!el.dataset.zh)el.dataset.zh=el.textContent;
    el.textContent=t(el.dataset.zh,el.dataset.en);
  });
  $("lang").textContent=t("English","中文");
  $("plot").setAttribute("aria-label",t("导频频谱","Pilot spectrum"));
  renderBoard();refresh();
}

function agentTask(){
  const seed=JSON.stringify(current||best.pilots);
  const bestSet=JSON.stringify(best.pilots);
  const threshold=fmt(best.mu_worst);
  return t(
    "请在解压的求解包目录中完成 pilot64-v1。先读 TASK.md，用 python score.py start64.json best.json 复算参考值。当前试算布局 "+seed+"，本站最低公开分数 "+threshold+"，对应 "+bestSet+"。在 −26 到 26 的整数中排除 0，选出 8 个不同位置。对保留集合 Q，取 d=1..15 时 |Σ exp(2πikd/64)|/|Q| 的最大值，求和遍历 k∈Q。最小化任意丢失一个导频后的最坏值，主目标 ≤ 0.5411472162，争取更低并保持完整接收 ≤ 0.3816849984。对照 board.json 排除重复。请在本地搜索，给出搜索方法、不同候选数和局限。把候选保存为只有 task 和 pilots 的 answer.json，分别运行 python score.py answer.json 和 python verify.py answer.json。报告两个分数和最不利丢失位置。若没有改进请明确说明。不要修改评测器、联网或自动提交。",
    "Work in the extracted pilot64-v1 kit. Read TASK.md. Recompute the references with python score.py start64.json best.json. Current selection "+seed+". Best published score "+threshold+" at "+bestSet+". Pick eight distinct nonzero integers in [-26,26]. For each retained set Q compute the maximum over d=1..15 of |sum over k in Q of exp(2*pi*i*k*d/64)| / |Q|. Minimize the worst value after any one loss. Target <= 0.5411472162 and aim to beat the best score while keeping full-set coherence <= 0.3816849984. Exclude repeats listed in board.json. Search locally. Describe the method, unique candidate count and limitations. Save just task and pilots in answer.json, then run python score.py answer.json and python verify.py answer.json. Report both scores and the worst missing pilot. If there is no improvement, say so. Do not modify the scorer, access the network or submit anything."
  );
}
async function copyValue(value,id,success){
  try{
    await navigator.clipboard.writeText(value);
    $("fallback").hidden=true;
    note(id,success);
  }catch{
    const field=id==="copyResult"?$("answer"):$("fallback");
    field.value=value; field.hidden=false; field.focus();field.select();
    note(field===$("answer")?id:"notice",t("内容已选中，请手动复制。","Text selected. Please copy manually."));
  }
}
$("task").onclick=()=>copyValue(agentTask(),"notice",t("已复制任务。请将求解包解压后交给 Agent。","Task copied. Give your agent the extracted kit."));
$("tones").oninput=refresh;
$("example").onclick=()=>setPilots(initial.pilots.map(x=>x===6?23:x));
$("reset").onclick=()=>setPilots(initial.pilots);
$("lang").onclick=()=>{en=!en;render()};
$("login").oninput=updateForm;
$("newFile").target="_blank";
$("newFile").rel="noopener noreferrer";
$("prepare").onclick=()=>{
  $("submit").hidden=false;
  updateForm();
  $("submit").scrollIntoView({block:"nearest"});
  if(ready)$("login").focus({preventScroll:true});
};
$("hideForm").onclick=()=>{$("submit").hidden=true;$("prepare").focus()};
$("copyAnswer").onclick=()=>{
  if(ready)copyValue(answer(),"copyResult",t("答案已复制。请粘贴到新文件中。","Copied. Paste into the new file."));
};
$("import").onclick=()=>$("file").click();
$("file").onchange=async e=>{
  const file=e.target.files[0];e.target.value="";
  if(!file)return;
  try{
    if(file.size>4096)throw Error();
    const values=validateFile(await file.text());
    if(!values)throw Error();
    setPilots(values);
  }catch{
    note("message",t("导入失败。请检查版本、8 个互异位置及 4096 字节限制。原布局未变。","Invalid file. Check the version, eight distinct pilots and 4096-byte limit. The prior layout is unchanged."),true);
  }
};
$("save").onclick=()=>{
  if(!current)return;
  const blob=new Blob([answer()+"\n"],{type:"application/json"});
  const a=document.createElement("a");a.href=URL.createObjectURL(blob);a.download="answer.json";
  document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(a.href),1000);
};
$("share").onclick=()=>{
  if(!current)return;
  const url=new URL(location.href);url.hash="p="+current.join(",");url.search="";
  copyValue(url.href,"shareResult",t("已复制含这 8 个位置的链接。","Layout link copied."));
};
function loadHash(){
  if(location.hash.startsWith("#p=")){
    const parsed=parsePilots(location.hash.slice(3));
    if(parsed){setPilots(parsed);$("lab").scrollIntoView()}
    else note("message",t("链接里的布局无效。","The linked layout is invalid."),true);
  }
  if(location.hash==="#method")$("method").open=true;
}
window.addEventListener("hashchange",loadHash);
document.querySelector('a[href="#method"]').onclick=()=>{$("method").open=true};
if(repoURL){
  for(const [id,suffix] of [["guide","#contribute"],["source",""],["spec","/blob/main/TASK.md"]]){
    $(id).hidden=false;$(id).href=repoURL+suffix;
  }
}
$("offline").hidden=online;
$("share").hidden=location.protocol==="file:";
if(location.protocol==="file:")$("kit").hidden=true;
$("tones").value=initial.pilots.join(", ");
render();
loadHash();

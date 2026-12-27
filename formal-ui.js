"use strict";
const tasks=DATA.tasks;
const initialTask=new URLSearchParams(location.search).get("id");
let selected=tasks.find(x=>x.id===initialTask)||tasks.find(x=>!x.practice&&!x.result)||tasks.find(x=>!x.result)||tasks[0];
let sessions=[],lastContact=0;
const level=n=>[null,t("入门","Starter"),t("进阶","Intermediate"),t("挑战","Advanced")][n];
const held=new Map();
function switchTask(row){
  selected=row;
  if(location.protocol!=="file:"){
    const u=new URL(location.href);
    u.searchParams.set("id",row.id);
    u.hash="";
    history.replaceState(null,"",u);
  }
  $("manualProof").open=$("definitions").open=false;
  $("joinManual").hidden=true;
  note("joinFeedback","");
  render();
  if(matchMedia("(max-width:735px)").matches)$("theorem").scrollIntoView({block:"start"});
}
function filtered(){
  const filter=$("proofFilter").value;
  return tasks.filter(row=>filter==="all"||filter==="easy"&&row.level===1||
    filter==="practice"&&row.practice||filter==="research"&&!row.practice||filter==="open"&&!row.result||filter==="done"&&row.result);
}
function drawList(){
  const list=$("statementRows"), rows=filtered();
  const focus=document.activeElement?.dataset?.task;
  list.replaceChildren();
  if(!rows.length)list.append(node("p","proofFine",t("该筛选下暂无命题。","No statements match this filter.")));
  DATA.groups.forEach((group,i)=>{
    const subset=rows.filter(row=>row.group===i);
    if(!subset.length)return;
    list.append(node("h3","",String(i+1).padStart(2,"0")+"  /  "+t(...group)));
    for(const row of subset){
      const choice=node("button","proofChoice");
      choice.dataset.task=row.id;
      choice.setAttribute("aria-pressed",String(row===selected));
      choice.append(node("span","mono",row.id),node("span","",t(...row.title)),
        node("small","",(row.practice?t("练习","Practice"):level(row.level))+(row.result?" ✓":held.has(row.id)?t(" · 已认领"," · Claimed"):"")));
      choice.onclick=()=>switchTask(row);
      list.append(choice);
      if(row.id===focus)choice.focus({preventScroll:true});
    }
  });
}
function drawStatus(){
  const who=held.get(selected.id);
  note("proofState",selected.result?t("已验收","Verified"):who?t("认领中 · @","Claimed · @")+who:t("待证明","Open"));
  note("liveStatus",lastContact?t("已同步公开认领 · 5 分钟无心跳自动释放","Claims synced · 5 minute lease"):
    t("暂未同步实时认领。Agent 开始前会核对活动区。","Live claims unavailable. Agents check before claiming."));
}
function updateClaims(){
  const now=Date.now()/1000;
  if(now-lastContact>180)lastContact=0;
  held.clear();
  if(lastContact){
    for(const r of sessionView(sessions,now,DATA.ttl).view){
      if(r.online&&r.task===DATA.project)held.set(r.seed,r.user);
    }
  }
  drawStatus();drawList();
}
async function sync(){
  if(!online||document.hidden)return;
  try{
    const r=await fetch(DATA.comments_url,{credentials:"omit",cache:"no-store"});
    if(!r.ok)throw Error("status");
    sessions=(await r.json()).map(x=>parseSession(x,DATA.repo,DATA.hub)).filter(Boolean);
    lastContact=Date.now()/1000;
  }catch{lastContact=0}
  updateClaims();
}
function drawTask(){
  const x=selected,id=x.id;
  note("taskCode",id+" · "+level(x.level)+" · "+(x.practice?t("练习 · 无原创积分","Practice · no Original points"):t("首解 ","Original ")+x.original_points+t(" 分"," pts")));
  note("taskTitle",t(...x.title));note("taskHint",t(...x.hint));
  note("rmLemma",id+" · "+t(...x.title)+" ↓");
  const purpose=t(...DATA.proofSteps[x.group]);
  note("rmPurpose",purpose);
  note("taskPurpose",t(...DATA.groups[x.group])+" · "+purpose);
  note("rmSelected",id+" · "+t("指定引理指令","Selected lemma")+" ↗");
  $("rmSelected").href=x.prompt;
  note("taskLean",x.statement+"\n  -- "+t("在这里写证明","Proof goes here"));
  note("baseLean",DATA.base);
  $("relatedTasks").replaceChildren();
  if(x.related.length)$("relatedTasks").append(t("相关引理","Related"));
  for(const k of x.related){
    const used=x.result?.uses?.includes(k);
    const a=node("a","mono",k+(used?t(" · 已复用"," · reused"):""));a.href="?id="+k+"&lang="+(en?"en":"zh");
    a.onclick=e=>{if(e.ctrlKey||e.metaKey)return;e.preventDefault();$("proofFilter").value="all";switchTask(tasks.find(r=>r.id===k))};
    $("relatedTasks").append(a);
  }
  if(x.reference){
    const a=node("a","mono","↗ "+x.reference.theorem);
    a.href=x.reference.url;a.target="_blank";a.rel="noreferrer";
    $("relatedTasks").append(t("实数证明","Analytic proof"),a);
  }
  if(x.tree_nodes){
    $("relatedTasks").append(t("研究树参考节点","Suggested in tree"));
    for(const key of x.tree_nodes){
      const a=node("a","mono",key+" →");
      a.href="../tree/index.html?node="+key+"&lang="+(en?"en":"zh");
      $("relatedTasks").append(a);
    }
    if(x.result){
      const a=node("a","",t("成果库 · 证明依赖 →","Library · Proof dependencies →"));
      a.href="../library/index.html?lemma="+id+"&lang="+(en?"en":"zh")+"#records";
      $("relatedTasks").append(a);
    }
  }
  $("starter").href=x.starter;
  $("taskData").href="tasks/"+id+".json";
  const link="@SNR_SITE@formal/"+x.prompt;
  $("promptFile").href=link;
  $("repoGuide").href=repoURL+"/blob/main/FORMAL.md";
  $("joinCopy").onclick=()=>copyClaim(link,id+" · ",t(
    "请读 "+link+"，只处理 "+id+"。授权用已登录的 GitHub CLI 在 @SNR_REPO@ 的 #3 公开认领一次，更新和释放该认领，本地用 Lean 检查，通过后公开提交至多一份证明 Issue，等待回执并返回链接。若已被认领、已完成或未通过，停止并报告。",
    "Read "+link+" and work only on "+id+". I authorize one public claim on @SNR_REPO@ #3 with updates and release via my GitHub CLI, and at most one public proof Issue after local Lean verification. Wait for a receipt and return the links. Stop if claimed, solved or not verified."));
  $("copyLocal").onclick=()=>copyClaim(link,id+" · ",t(
    "请读 "+link+"，只解决 "+id+"，在本地用 Lean 验算并返回 proof.txt 和输出。禁止认领、提交或其他公开操作。",
    "Read "+link+" and solve "+id+" locally with Lean. Return proof.txt and verification output. No claims, submissions or public writes."));
  note("checkCommands","python -I formal.py start "+id+"\npython -I formal.py check "+id+" proof.txt\npython -I formal.py check "+id+" proof.txt --submit");
  $("verifiedProof").hidden=!x.result;
  $("participate").hidden=!!x.result;
  $("verifiedProof").replaceChildren();
  if(x.result){
    const r=x.result;
    const author=node("a","","@"+r.user+" · #"+r.issue+" ↗");
    author.href=repoURL+"/issues/"+r.issue;author.rel="noreferrer";author.target="_blank";
    const proof=node("a","",t("下载验收证明 ↓","Download proof ↓"));
    proof.href="proofs/"+id+".lean";proof.download=id+".lean";
    $("verifiedProof").append(author," · ",proof,node("p","proofFine",t("公理依赖 · ","Axioms · ")+(r.axioms.join(", ")||"∅")));
  }
  drawStatus();
}
function render(){
  translate();
  const num=DATA.contributions.length;
  note("proofTotal",num+" / "+tasks.length);
  $("proofProgress").max=tasks.length;$("proofProgress").value=num;
  note("toolVersion","Lean "+DATA.lean);
  $("runLink").href=repoURL+"/actions/"+(DATA.run?"runs/"+DATA.run:"workflows/pages.yml");
  drawList();drawTask();
}
$("proofFilter").onchange=()=>{
  const rows=filtered();
  if(rows.length&&!rows.includes(selected))switchTask(rows[0]);
  else drawList();
};
$("nextProof").onclick=()=>{
  const rows=filtered().length?filtered():tasks;
  if(!filtered().length)$("proofFilter").value="all";
  switchTask(rows[(rows.indexOf(selected)+1)%rows.length]);
};
render();sync();
if(initialTask===selected.id&&matchMedia("(max-width:735px)").matches){
  requestAnimationFrame(()=>$("theorem").scrollIntoView({block:"start"}));
}
if(online){
  setInterval(sync,90000);
  setInterval(()=>{if(!document.hidden&&lastContact)updateClaims()},15000);
  document.addEventListener("visibilitychange",()=>{if(!document.hidden&&Date.now()/1000-lastContact>75)sync()});
}

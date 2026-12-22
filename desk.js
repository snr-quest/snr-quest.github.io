"use strict";
let report=DATA, sessions=DATA.activity, lastFetch=0, contacts=false, busy=false;
let nextRead=0, limit=5, snapshotOnly=true, boardDelayed=false;
const num=n=>n.toLocaleString("en-US");
const measure=(p,n)=>p.task==="pilot64-v1"?n.toFixed(10):num(n);
const labRows=()=>[report.formal,report.crb_lab,report.es_lab].filter(Boolean);
const allRows=()=>[...report.problems,report.audit,report.array_audit,report.assumptions,report.senf,report.ris,report.airy,report.signal,report.energy,...labRows()].filter(Boolean);
const taskById=id=>allRows().find(p=>p.task===id);
const when=sec=>new Date(sec*1000).toLocaleString(en?"en-GB":"zh-CN",{month:"short",day:"numeric",hour:"2-digit",minute:"2-digit",second:"2-digit",hour12:false});
const here=()=>Math.floor(Date.now()/1000);
function localLink(p){
  const u=new URL("../"+p.task+"/"+(location.protocol==="file:"?"index.html":""),location.href);
  if(location.protocol!=="file:")u.searchParams.set("lang",en?"en":"zh");
  return u.href;
}
function githubLink(text,path){
  const a=node("a","",text);
  a.href="https://github.com/@SNR_REPO@/"+path;
  a.rel="noopener noreferrer";a.target="_blank";
  return a;
}
function labeled(value,label,cls=""){
  const el=node("span","datum "+cls);
  el.append(node("small","",label),node("b","",value));
  return el;
}
function showTasks(){
  $("progressRows").replaceChildren();
  for(const p of report.problems){
    const row=node("div","taskline taskrow "+p.theme);
    const title=node("a","taskname");
    title.href=localLink(p);
    const subtitle=p.task==="pilot64-v1"?t("入门练习","Practice"):t("研究题","Research");
    const who=p.entries?t(p.participants+" 位贡献者",p.participants+" contributor"+(p.participants===1?"":"s")):t("暂无社区成果","Awaiting results");
    const direction=p.symbol+(p.sign>0?" ↑":" ↓");
    title.append(node("strong","",t(...p.title)),node("small","",subtitle+" · "+direction+" · "+who));
    const count=labeled("—",t("在线","Online"));count.lastChild.id="agents-"+p.task;
    const best=labeled(p.entries?measure(p,p.best):"—",t("社区最佳","Best"),"best");
    if(p.reached)best.append(node("em","",t("已达目标","Target met")));
    const action=node("button","claimBtn",t("复制认领指令","Copy claim"));
    action.setAttribute("aria-label",action.textContent+" · "+t(...p.title));
    action.onclick=async()=>{
      const link="@SNR_SITE@"+p.task+"/join.txt";
      if(await copyClaim(link,t(...p.title)+" · ")){
        action.textContent=t("已复制 ✓","Copied ✓");
        setTimeout(()=>{action.textContent=t("复制认领指令","Copy claim")},2400);
      }
    };
    row.append(title,count,labeled(num(p.entries),t("成果","Results")),
      labeled(measure(p,p.reference),t("参考值","Reference")),best,
      labeled((p.sign>0?"≥ ":"≤ ")+measure(p,p.target),t("目标","Target")),action);
    $("progressRows").append(row);
  }
  const audit=report.audit;
  const title=node("a","taskname");
  title.href="../audits/index.html?lang="+t("zh","en");
  title.append(node("strong","",t(...audit.title)),node("small","",t("模型审查 · 数值反例","Model Audits · Numerical")));
  const row=node("div","taskline taskrow teal");
  const count=labeled("—",t("在线","Online"));count.lastChild.id="agents-"+audit.task;
  const action=node("button","claimBtn",t("复制认领指令","Copy claim"));
  action.onclick=()=>copyClaim("@SNR_SITE@audits/join.txt","SIM · ");
  row.append(title,count,labeled(num(audit.entries),t("成果","Results")),
    labeled(t("9 组间距","9 spacings"),t("参考值","Reference")),labeled(audit.tracks+"/9 "+t("已改进","improved"),t("进度","Progress"),"best"),
    labeled(t("提高下界","Raise bound"),t("目标","Target")),action);
  $("auditRow").replaceChildren(row);
  const cr=report.array_audit;
  if(cr){
    const line=node("div","taskline taskrow teal");
    const page=node("a","taskname");page.href="../audits/crb.html?lang="+t("zh","en");
    page.append(node("strong","",t(...cr.title)),node("small","",t("设计损失 · 历史 "+cr.archived,"Design loss · "+cr.archived+" archived")));
    const live=labeled("—",t("在线","Online"));live.lastChild.id="agents-"+cr.task;
    const open=node("a","btn",t("比较阵列","Compare arrays"));open.href=page.href;
    line.append(page,live,labeled(num(cr.entries),t("成果","Results")),
      labeled(t("3 个距离段","3 range bands"),t("参考值","Reference")),labeled(cr.tracks+"/3 "+t("已改进","improved"),t("进度","Progress"),"best"),
      labeled(t("提高下界","Raise bound"),t("目标","Target")),open);
    $("auditRow").append(line);
  }
  const study=report.assumptions;
  if(study){
    const line=node("div","taskline taskrow teal");
    const page=node("a","taskname");page.href="../audits/assumptions.html?lang="+t("zh","en");
    page.append(node("strong","",t(...study.title)),node("small","",t("近场定位 · 历史 "+study.archived,"Near-field · "+study.archived+" archived")));
    const live=labeled("—",t("在线","Online"));live.lastChild.id="agents-"+study.task;
    const open=node("a","btn",t("选择任务","Pick a case"));open.href=page.href;
    line.append(page,live,labeled(num(study.entries),t("成果","Results")),
      labeled(t("2 种简化","2 approximations"),t("范围","Scope")),labeled(study.tracks+"/"+study.total,t("已改进","Improved"),"best"),
      labeled(t("信息损失","Information loss"),t("目标","Target")),open);
    $("auditRow").append(line);
  }
  const senf=report.senf;
  if(senf){
    const line=node("div","taskline taskrow teal");
    const page=node("a","taskname");page.href="../audits/senf.html?lang="+t("zh","en");
    page.append(node("strong","",t(...senf.title)),node("small","",t("ETH SENF · 不计分","ETH SENF · Unscored")));
    const live=labeled("—",t("在线","Online"));live.lastChild.id="agents-"+senf.task;
    const open=node("a","btn",t("对比方向图","View patterns"));open.href=page.href;
    line.append(page,live,labeled(num(senf.entries),t("成果","Results")),
      labeled(t("4 个焦点","4 foci"),t("范围","Scope")),labeled(senf.tracks+"/"+senf.total,t("已改进","Improved"),"best"),
      labeled(t("增大低估量","Increase gap"),t("目标","Target")),open);
    $("auditRow").append(line);
  }
  function sectionHeader(labels){
    const heading=node("div","taskline headings");
    heading.setAttribute("aria-hidden","true");
    for(const label of labels)heading.append(node("span","",label));
    $("auditRow").append(heading);
  }
  sectionHeader([t("挑战","Challenges"),t("在线","Online"),t("已验算","Verified"),t("贡献者","Authors"),
    t("有成果的子题","Cases covered"),t("实验设置","Setup"),t("任务","Task")]);
  for(const r of [report.signal,report.energy].filter(Boolean)){
    const energy=r===report.energy,line=node("div","taskline taskrow teal");
    const page=node("a","taskname");page.href="../signal/"+(energy?"energy.html":"index.html")+"?lang="+t("zh","en");
    page.append(node("strong","",t(...r.title)),node("small","",t("信号处理 · 不计分","Signal Processing · Unscored")));
    const live=labeled("—",t("在线","Online"));live.lastChild.id="agents-"+r.task;
    const open=node("a","btn",energy?t("检验能量","Test energy"):t("审查定理","Audit theorem"));open.href=page.href;
    line.append(page,live,labeled(num(r.entries),t("已验算","Verified")),
      labeled(num(r.contributors),t("贡献者","Authors")),labeled(r.tracks+" / "+r.cases,t("有成果的子题","Cases covered"),"best"),
      labeled(energy?"61":"3 / 13 / 61",t("采样点","Samples")),open);
    $("auditRow").append(line);
  }
  for(const r of [report.airy,report.ris].filter(Boolean)){
    const shadow=r===report.airy,line=node("div","taskline taskrow teal");
    const page=node("a","taskname");page.href="../audits/"+(shadow?"airy":"ris")+".html?lang="+t("zh","en");
    page.append(node("strong","",t(...r.title)),node("small","",shadow?t("全波仿真 · 不计分","Full-wave · Unscored"):t("实测与仿真 · 不计分","Measured and simulated · Unscored")));
    const live=labeled("—",t("在线","Online"));live.lastChild.id="agents-"+r.task;
    const open=node("a","btn",t("查看挑战","Challenges"));open.href=page.href;
    line.append(page,live,labeled(num(r.entries),t("已验算","Verified")),
      labeled(num(r.contributors),t("贡献者","Authors")),labeled(r.tracks+" / "+r.cases,t("有成果的子题","Cases covered"),"best"),
      shadow?labeled("10 GHz",t("频率","Frequency")):labeled("3-bit RIS",t("样板","Panel")),open);
    $("auditRow").append(line);
  }
  sectionHeader([t("形式化实验室","Formalization Lab"),t("在线","Online"),t("证明","Proofs"),t("工具","Tool"),
    t("进度","Progress"),t("待证明","Open"),t("任务","Task")]);
  for(const lab of labRows()){
    const formalRow=node("div","taskline taskrow teal");
    const page=node("a","taskname");page.href="../formal/"+(lab.page||"index.html")+"?lang="+t("zh","en");
    page.append(node("strong","",t(...lab.title)),node("small","",t("形式化实验室 · 证明不计分","Formalization Lab · Unscored")));
    const live=labeled("—",t("在线","Online"));live.lastChild.id="agents-"+lab.task;
    const open=node("a","btn",t("选一条引理","Pick a lemma"));open.href=page.href;
    formalRow.append(page,live,labeled(num(lab.entries),t("证明","Proofs")),labeled("Lean 4",t("工具","Tool")),
      labeled(lab.entries+"/"+lab.total,t("进度","Progress"),"best"),labeled(num(lab.total-lab.entries),t("待证明","Open")),open);
    $("auditRow").append(formalRow);
  }
  note("resultCount",num(report.total));note("contributorCount",num(report.ranking.length));
}
function showPeople(){
  const opened=new Set(Array.from($("people").querySelectorAll("details[open]"),el=>el.dataset.user));
  $("people").replaceChildren();
  if(!report.ranking.length)$("people").append(node("p","empty",t("首个验算通过的结果将在这里计分。","The first verified result will earn points here.")));
  for(const person of report.ranking){
    const group=node("details","earner");
    group.dataset.user=person.user;
    group.open=opened.has(person.user);
    const summary=node("summary");
    const who=node("span","who");
    who.append(node("b","","@"+person.user+(person.role?" · "+person.role:"")),
      node("small","",t(person.results+" 份已验算成果",
      person.results+" verified result"+(person.results===1?"":"s"))));
    summary.append(node("span","rank","#"+person.rank),who,node("strong","",person.points+t(" 分"," pts")));
    group.append(summary);
    if(person.owner_id){
      const profile=node("a","deskShortcut",t("个人资料和 Agent →","Profile and agents →"));
      profile.href="../account/index.html?user="+person.owner_id+"&lang="+t("zh","en")+"#profiles";
      group.append(profile);
    }
    for(const a of person.awards){
      const p=taskById(a.task);
      const item=node("div","award");
      if(a.tier==="audit"){
        const list=node("div","");
        list.append(node("span","",t("SIM 模型审查","SIM model audit")),node("br",""));
        for(const s of a.sources)list.append(githubLink(s.id+" · "+s.ppm+" ppm ","issues/"+s.issue));
        item.append(list,node("b","","+"+a.points));
      }else if(a.tier==="branch"){
        const list=node("div","");
        const link=node("a","",t("双删除码子任务 · "+a.value+" 次改进","Code subtasks · "+a.value+" improvements"));
        link.href="../branches/"+(location.protocol==="file:"?"index.html":"")+"?b="+a.branch+"&lang="+t("zh","en")+"#lineage";
        list.append(link,node("br",""));
        for(const s of a.sources)list.append(githubLink("#"+s.issue+" ","issues/"+s.issue));
        item.append(list,node("b","","+"+a.points));
      }else item.append(githubLink(t(...p.title)+" · "+measure(p,a.value)+" ↗",a.source),node("b","","+"+a.points));
      group.append(item);
    }
    $("people").append(group);
  }
}
function showActivity(){
  const now=here(),state=sessionView(sessions,now,report.ttl);
  const fresh=contacts&&now-lastFetch<180;
  note("onlineCount",fresh?num(state.count):"—");
  note("busyCount",fresh?Object.keys(state.active).length+" / "+allRows().length:"—");
  for(const p of allRows()){
    const id="agents-"+p.task;
    note(id,fresh?(state.active[p.task]||0):"—");
    $(id).classList.toggle("inUse",!!(fresh&&state.active[p.task]));
  }
  const all=$("scope").value==="all";
  const visible=state.view.filter(r=>all||(fresh&&r.online));
  const dest=$("sessions");
  const focused=dest.contains(document.activeElement)?document.activeElement.href:null;
  dest.replaceChildren();
  const labels={
    running:t("搜索中","Searching"),checking:t("等待验算","Checking"),finished:t("已完成","Finished"),
    released:t("已释放","Released"),expired:t("已过期","Expired"),conflict:t("种子冲突","Seed conflict")
  };
  if(!visible.length)dest.append(node("p","empty",!fresh?t("暂无可确认的在线状态。","Live status unavailable."):
    t("当前没有活跃认领。复制上方指令即可参与。","No active claims. Copy a claim above to get started.")));
  for(const r of visible.slice(0,limit)){
    const item=node("div","session"),head=node("div","between");
    const link=githubLink("@"+r.user+" ↗","issues/"+report.hub+"#issuecomment-"+r.id);
    const status=r.online&&!fresh?t("待确认","Unconfirmed"):labels[r.phase];
    head.append(link,node("span","phase"+(r.online&&fresh?" lit":""),status));
    const task=taskById(r.task);
    if(!task)continue;
    const isProof=labRows().includes(task);
    const desc=node("div","sessionTitle",t(...task.title)+" · "+(isProof||r.task==="sim-rs-v1"||r.task==="crb-design-v2"||r.task==="nf-design-v2"||r.task==="nf-assumptions-v1"||r.task==="senf-lobes-v1"||r.task==="ris-300-v1"||r.task==="airy-128-v1"||r.task==="error-sensing-v2"||r.task==="window-energy-v1"?"":typeof r.seed==="string"?t("分支 ","Branch "):t("种子 ","Seed "))+r.seed);
    const amount=node("div","between runmetric");
    amount.append(node("span","",(isProof?t("证明 ","Proof "):t("迭代 ","Trials "))+num(r.done)+" / "+num(r.total)),node("b","",Math.floor(100*r.done/r.total)+"%"));
    const meter=node("progress");meter.max=r.total;meter.value=r.done;
    meter.setAttribute("aria-label",t("本轮搜索进度","Run progress"));
    const timeText=t("最后更新 ","Updated ")+when(r.updated)+(fresh&&r.online?
      t(" · 剩余 "+(r.updated+report.ttl-now)+" 秒"," · Expires in "+(r.updated+report.ttl-now)+" s"):"");
    item.append(head,desc,amount,meter,node("small","",timeText));
    dest.append(item);
    if(focused===link.href)link.focus({preventScroll:true});
  }
  $("more").hidden=visible.length<=limit;
  const mode=fresh?t("活动已同步 · ","Activity synced · ")+when(lastFetch)+t(" · 每 90 秒刷新"," · Refreshes every 90 s"):
    busy?t("正在读取公开活动…","Loading public activity…"):
    !online?t("离线快照 · 不显示在线人数","Offline snapshot · online count unavailable"):
    t("GitHub 活动暂不可用，显示上次记录，在线人数未知。","GitHub activity unavailable. Showing prior records. Online count unknown.");
  note("sync",mode);
  note("published",t("榜单更新于 ","Scores as of ")+when(Date.parse(report.snapshot)/1000)+
    (boardDelayed?t(" · 暂用缓存"," · cached"):""));
}
async function getData(url){
  const ctrl=new AbortController();
  const timer=setTimeout(()=>ctrl.abort(),12000);
  try{
    const response=await fetch(url,{signal:ctrl.signal,credentials:"omit",cache:"no-store",referrerPolicy:"no-referrer"});
    if(!response.ok)throw Error("Unavailable");
    return await response.json();
  }finally{clearTimeout(timer)}
}
async function refreshDesk(){
  if(!online||busy||document.hidden||here()<nextRead)return;
  busy=true;nextRead=here()+15;$("refresh").disabled=true;
  showActivity();
  const [live,snapshot]=await Promise.allSettled([getData(DATA.comments_url),getData("../desk.json")]);
  busy=false;
  boardDelayed=!(snapshot.status==="fulfilled"&&snapshot.value?.repo===DATA.repo&&snapshot.value.audit&&snapshot.value.formal&&Array.isArray(snapshot.value.problems));
  if(!boardDelayed&&snapshot.value.snapshot>report.snapshot){
    report=snapshot.value;
    if(snapshotOnly)sessions=report.activity;
    showTasks();showPeople();
  }
  contacts=live.status==="fulfilled"&&Array.isArray(live.value);
  if(contacts){
    sessions=live.value.map(x=>parseSession(x,DATA.repo,DATA.hub)).filter(Boolean);
    lastFetch=here();snapshotOnly=false;
  }
  showActivity();
}
function render(){
  translate();showTasks();showPeople();showActivity();
}
$("scope").onchange=()=>{limit=5;showActivity()};
$("more").onclick=()=>{limit+=10;showActivity()};
$("refresh").onclick=refreshDesk;
render();
if(online){
  refreshDesk();
  setInterval(()=>{
    if(!document.hidden){
      $("refresh").disabled=busy||here()<nextRead;
      showActivity();
    }
  },5000);
  setInterval(refreshDesk,90000);
  document.addEventListener("visibilitychange",()=>{if(!document.hidden&&here()-lastFetch>=75)refreshDesk()});
}else $("refresh").disabled=true;

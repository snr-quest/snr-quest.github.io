"use strict";
const wanted=Number(new URL(location.href).searchParams.get("b"));
let selected=DATA.cases[wanted-1]?.id||1,layer=-1,page=0,kind="pack",report=DATA;
let live=false,updated=0,leases=[],occupied=new Map(),downloading="",busy=false;
const label=id=>"B"+String(id).padStart(4,"0");
const quantity=x=>x.toLocaleString("en-US");
const current=()=>report.cases[selected-1];
const button=(title,action,pressed)=>{
  const el=node("button","",title);el.type="button";el.onclick=action;
  if(pressed!==undefined)el.setAttribute("aria-pressed",String(pressed));
  return el;
};
const phase=r=>r.state==="excluded"?t("已排除","Excluded"):r.state==="reached"?t("已达标","Reached"):
  occupied.has(r.id)?t("已认领","Claimed"):live?t("可认领","Available"):t("待确认","Unknown");
function showTree(){
  $("layers").replaceChildren();
  for(let i=-1;i<=7;i++){
    const b=button(i<0?t("全部","All"):String(i),()=>{layer=i;resetFilter(false)},i===layer);
    b.setAttribute("aria-label",i<0?b.textContent:t("选入 "+i+" 个外侧码字","Include "+i+" outer words"));
    $("layers").append(b);
  }
  note("closedCount",t("已达标或排除 ","Settled ")+report.cases.filter(r=>r.state!=="open").length);
}
function filtered(){
  const q=$("findId").value.trim().toUpperCase(),scope=$("scopeFilter").value;
  return report.cases.filter(r=>{
    if(layer!==-1&&r.take.length!==layer)return false;
    if(q&&!((/^\d+$/.test(q)&&r.id===Number(q))||label(r.id).startsWith(q)))return false;
    if(scope==="claimed")return occupied.has(r.id);
    if(scope==="free")return live&&!occupied.has(r.id)&&r.state==="open";
    if(scope==="changed")return r.history.length>0;
    if(scope==="closed")return r.state!=="open";
    return true;
  });
}
function resetFilter(all=true){
  if(all)layer=-1;
  $("findId").value="";$("scopeFilter").value="all";page=0;
  const first=filtered()[0];if(first)choose(first.id,false);
  showTree();showList();
}
function showList(){
  const rows=filtered(),pages=Math.max(1,Math.ceil(rows.length/6));
  page=Math.min(page,pages-1);
  note("found",quantity(rows.length));note("paging",(page+1)+" / "+pages);
  $("prev").disabled=page===0;$("next").disabled=page+1===pages;
  const area=$("listRows");
  area.replaceChildren();
  if(!rows.length)area.append(node("p","empty",t("没有符合条件的分支。","No matching branches.")));
  for(const row of rows.slice(page*6,page*6+6)){
    const b=button("",()=>choose(row.id,true),row.id===selected);
    b.append(node("b","mono",label(row.id)),node("small","",quantity(row.size)+t(" 候选"," words")),
      node("span","tagStatus",phase(row)));
    area.append(b);
  }
  note("liveText",live?t("认领每 90 秒同步","Claims sync every 90 s"):
    busy?t("正在同步认领…","Syncing claims…"):t("认领状态未知，客户端会复查","Status unknown. Client rechecks."));
}
function choose(id,scroll){
  selected=id;
  if(location.protocol!=="file:"){
    const u=new URL(location.href);u.searchParams.set("b",id);u.hash="";
    history.replaceState(null,"",u);
  }
  $("proofFile").value="";note("verdict","");
  showList();showDetail();
  if(scroll&&matchMedia("(max-width:750px)").matches)$("selected").scrollIntoView();
}
function showLease(){
  const row=current(),session=occupied.get(selected);
  const stamp=session?" · @"+session.user+" · "+session.done+" / "+session.total:"";
  note("claimStatus",phase(row)+stamp);
  $("specific").disabled=row.state!=="open"||!!session;
}
function showDetail(){
  const row=current();
  note("caseName",label(selected)+" · "+quantity(row.size)+t(" 个候选"," candidates"));
  const list=row.take.join(", ")||t("无","None");
  note("condition",t("固定 127 个码字，另选外侧码字 "+list+"。","127 fixed words. Included outer words — "+list+"."));
  note("lo",row.low);note("goal",row.need);note("hi",row.high);
  note("packGoal",t("至少找出 "+(row.low+1)+" 个","Find at least "+(row.low+1)+" words"));
  note("coverGoal",t("分成至多 "+(row.high-1)+" 组","Use at most "+(row.high-1)+" groups"));
  for(const v of ["cover","pack"])$(v).setAttribute("aria-pressed",String(v===kind));
  note("description",kind==="pack"?t("从剩余候选中挑选码字。任意两个都不能删去两位后得到同一条 14 位串。比当前下界多一个就能贡献。",
    "Choose words with no shared 14-bit output after any two deletions. One more than the current lower bound counts."):
    t("把全部剩余候选分组，组内任意两词都要冲突。每组最多选一个，组数就是可证明的上界。","Partition every remaining candidate into groups. Every pair within a group must conflict, so at most one per group can be chosen."));
  note("runLocal","python -I branch.py --branch "+selected+" --kind "+kind+" --trials 64");
  $("joinManual").hidden=true;note("joinFeedback","");
  if(downloading)URL.revokeObjectURL(downloading);
  const file=new Blob([JSON.stringify(inputs(report,row))],{type:"application/json"});
  $("downloadCase").href=downloading=URL.createObjectURL(file);
  $("downloadCase").download=label(selected)+".json";
  showLease();showHistory();
}
function showHistory(){
  const row=current(),dest=$("paths");dest.replaceChildren();
  note("chainIntro",label(row.id)+t(" · 按公开验算顺序展示每次有效改进。"," · Verified improvements in issue order."));
  for(const k of ["pack","cover"]){
    const line=node("div","chain"),pack=k==="pack";
    line.append(node("strong","",pack?t("构造下界 ↑","Packing ↑"):t("证明上界 ↓","Bound ↓")),
      node("span","",t("初始 ","Base ")+row.base[pack?0:1]));
    for(const e of row.history.filter(h=>h.kind===k)){
      const a=node("a","","@"+e.user+" · "+e.value+" #"+e.issue);
      a.href="https://github.com/wjc1207/snr-quest/issues/"+e.issue;
      a.target="_blank";a.rel="noreferrer";
      line.append(node("i","","→"),a);
    }
    line.append(node("i","","→"),node("span","end",t("当前 ","Current ")+(pack?row.low:row.high)));
    dest.append(line);
  }
  const contributors=new Set(row.history.map(e=>e.user)).size;
  note("credits",contributors?t(contributors+" 位贡献者 · "+row.history.length+" 次改进",contributors+" contributors · "+row.history.length+" improvements"):
    t("这个分支还没有通过验算的社区改进。","No verified community improvements on this branch yet."));
  note("published",t("验算快照 · ","Scores as of ")+new Date(report.snapshot).toLocaleString(en?"en-GB":"zh-CN"));
}
function promptFor(id){
  const command="python -I branch.py --branch "+id+" --kind "+kind+" --trials 64 --track --submit --wait 180";
  const message=t("请读取 "+joinLink.href+"，按其中说明核对版本并执行一轮 "+command+" 。授权用已登录的 GitHub CLI 在 wjc1207/snr-quest 的 Issue #3 公开一条认领评论，更新进度并释放，另公开提交至多一份通过本地验证且有改进的子任务证据。请报告分支、上下界变化和回执。不要提交原题答案。",
    "Read "+joinLink.href+" and check the revision. Run once with "+command+". I authorize one public activity comment and updates on wjc1207/snr-quest issue #3 via my signed-in GitHub CLI, and at most one improved public branch certificate in the repo. Return branch, bounds and receipt. Do not submit to the parent task.");
  return copyClaim(joinLink.href,id==="auto"?"":label(id)+" · ",message);
}
function render(){translate();showTree();showList();showDetail()}
$("specific").onclick=()=>promptFor(selected);
$("joinCopy").onclick=()=>promptFor("auto");
for(const v of ["pack","cover"])$(v).onclick=()=>{kind=v;showDetail()};
$("prev").onclick=()=>{page--;showList()};
$("next").onclick=()=>{page++;showList()};
$("resetList").onclick=()=>resetFilter();
$("findId").oninput=$("scopeFilter").onchange=()=>{
  page=0;const rows=filtered();if(rows.length&&!rows.some(r=>r.id===selected))choose(rows[0].id,false);else showList();
};
$("proofFile").onchange=async()=>{
  const f=$("proofFile").files[0],row=current();if(!f)return;
  try{
    if(f.size>32768)throw Error("format");
    const result=checkBranch(inputs(report,row),await f.text());
    if(row.id!==selected)return;
    const pack=result.kind==="pack";
    const improved=row.state==="open"&&(pack?result.value>row.low:result.value<row.high);
    note("verdict",t("本地通过 · ","Valid · ")+(pack?t("下界 ","Lower bound "):t("上界 ","Upper bound "))+result.value+
      (improved?t(" · 有改进，尚未提交"," · Improvement, not submitted"):t(" · 无新增改进"," · No improvement")));
  }catch(err){
    const errors={word:"存在重复或范围外码字",scope:"版本或分支不匹配",collision:"码字冲突",group:"同组内存在兼容词",incomplete:"分组遗漏候选",format:"格式或文件大小错误"};
    note("verdict",t("未通过 · "+(errors[err.message]||"文件错误"),"Rejected · "+err.message),true);
  }
};
function refreshLeases(){
  const now=Math.floor(Date.now()/1000);
  live=now-updated<180;
  occupied=new Map();
  if(live)for(const s of sessionView(leases,now,report.ttl).view){
    if(s.online&&typeof s.seed==="string")occupied.set(Number(s.seed.slice(1)),s);
  }
  showList();showLease();
}
async function getJSON(url){
  const controller=new AbortController(),timer=setTimeout(()=>controller.abort(),12000);
  try{
    const res=await fetch(url,{signal:controller.signal,credentials:"omit",referrerPolicy:"no-referrer",cache:"no-store"});
    if(!res.ok)throw Error();
    return await res.json();
  }finally{clearTimeout(timer)}
}
async function sync(){
  if(!online||document.hidden||busy)return;
  busy=true;showList();
  const [a,b]=await Promise.allSettled([getJSON(DATA.comments_url),getJSON("../branches.json")]);
  busy=false;
  if(Array.isArray(a.value)){
    leases=a.value.map(x=>parseSession(x,DATA.repo,DATA.hub)).filter(Boolean);
    updated=Math.floor(Date.now()/1000);
  }else updated=0;
  if(b.value?.reference===DATA.reference&&b.value.task===DATA.task&&b.value.snapshot>report.snapshot){
    report=b.value;showTree();showDetail();
  }
  refreshLeases();
}
page=Math.floor((selected-1)/6);
render();
if(online){
  sync();setInterval(sync,90000);
  setInterval(()=>{if(!document.hidden&&live)refreshLeases()},15000);
  document.addEventListener("visibilitychange",()=>{if(!document.hidden&&Date.now()/1000-updated>=75)sync()});
}

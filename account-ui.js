"use strict";
const api="https://api.github.com", issues=api+"/repos/"+DATA.repo+"/issues";
let book=DATA,me=null,link=null,epoch=0;
const label=role=>role[0].toUpperCase()+role.slice(1);
const person=id=>book.users.find(u=>u.id===id);
const allowed=action=>!!me&&(book.permissions[me.role].includes(action)||
  (action==="decide_role"&&book.role_admins.includes(me.id)));
const owned=r=>r.owner_id===me?.id;
const selectedResult=()=>book.results.find(r=>r.issue===Number($("verifiedList").value));
const load=path=>getJSON("../"+path);
async function getJSON(url){
  const r=await fetch(url,{cache:"no-store",credentials:"omit",referrerPolicy:"no-referrer",redirect:"error"});
  if(!r.ok)throw Error(r.status===403||r.status===429?"limit":r.status===404?"missing":"network");
  return r.json();
}
function issueLink(n){
  const a=node("a","mono","#"+n+" ↗");
  a.href=repoURL+"/issues/"+n;a.rel="noreferrer";a.target="_blank";
  return a;
}
function preview(data){
  if(!me||!fresh(link))return clearSession();
  const {url,manual}=newIssue(DATA.repo,data);
  $("previewOwner").textContent=t("请确认 GitHub 当前登录账号为 ","Use the GitHub account ")+"@"+me.user;
  $("previewTitle").textContent=data.title;
  $("previewBody").value=data.body;
  $("manual").hidden=!manual;
  $("publish").href=url;
  $("preview").showModal();
}
$("dismiss").onclick=()=>$("preview").close();
$("publish").onclick=()=>setTimeout(()=>$("preview").close(),100);
$("cliDocs").href=repoURL+"/blob/main/ACCOUNTS.md";
function clearSession(){
  ++epoch;
  me=null;link=null;
  try{localStorage.removeItem(deviceStore)}catch{}
  $("preview").close();
  $("publishDevice").removeAttribute("href");$("publish").removeAttribute("href");
  for(const id of ["handle","agentName","modelName","resultData","previewBody"])$(id).value="";
  for(const id of ["loginStatus","submitStatus","registerStatus","verifyStatus"])note(id,"");
  $("startLogin").disabled=false;$("checkLogin").disabled=false;
  render();
}
function errorMessage(error){
  return error.message==="limit"?t("GitHub 暂时限制了请求，请稍后重试或使用 CLI。","GitHub rate limit reached. Retry later or use the CLI."):
    t("无法确认 GitHub 身份，请检查用户名、网络和浏览器存储权限。","Could not confirm identity. Check your username, connection and browser storage.");
}
async function prepareDevice(){
  if(link)return;
  const login=$("handle").value.trim(), stamp=++epoch;
  if(!validLogin(login))return note("loginStatus",t("请输入有效的 GitHub 用户名。","Enter a valid GitHub login."),true);
  $("startLogin").disabled=true;
  note("loginStatus",t("正在查找 GitHub 账号…","Looking up your GitHub account…"));
  try{
    if(!online)throw Error("offline");
    let user;
    try{user=await getJSON(api+"/users/"+login)}
    catch(error){if(error.message==="missing")throw error}
    if(user&&(!goodId(user.id)||user.type!=="User"||user.login.toLowerCase()!==login.toLowerCase()))throw Error("login");
    const pending={uid:user?.id??null,login:user?.login||login,secret:hex(crypto.getRandomValues(new Uint8Array(32))),started:Date.now()};
    if(!user)pending.keyLogin=login.toLowerCase();
    const key=await deviceKey(pending,DATA.repo);
    if(stamp!==epoch)return;
    localStorage.setItem(deviceStore,JSON.stringify(pending));
    link=pending;
    showDevice(key);
    note("loginStatus","");
    render();
  }catch(error){if(stamp===epoch)note("loginStatus",errorMessage(error),true)}
  finally{if(stamp===epoch)$("startLogin").disabled=false}
}
function showDevice(key){
  $("publishDevice").href=newIssue(DATA.repo,accountPayload("device",{key})).url;
}
async function restore(pagesOnly=false){
  if(!link)return;
  if(!fresh(link))return clearSession();
  const current=link,stamp=++epoch;
  note("loginStatus",t("正在向 GitHub 验证绑定…","Checking your device on GitHub…"));
  $("checkLogin").disabled=true;
  try{
    const key=await deviceKey(current,DATA.repo);
    if(stamp!==epoch)return;
    if(!current.issue)showDevice(key);
    const endpoint=current.issue?issues+"/"+current.issue:issues+"?state=open&sort=created&direction=desc&per_page=50&creator="+current.login;
    let found,viaPages=pagesOnly;
    if(!viaPages){
      try{
        const response=await getJSON(endpoint);
        found=(current.issue?[response]:response).find(item=>matchesDevice(item,current,key,DATA.repo));
      }catch(error){viaPages=error.message!=="missing"}
    }
    if(stamp!==epoch)return;
    let updated=false;
    if(viaPages||found){
      try{
        const latest=await load("accounts.json?check="+Date.now());
        if(stamp!==epoch)return;
        if(latest.repo!==DATA.repo)throw Error("repo");
        book=latest;
        updated=true;
      }catch(error){if(viaPages)throw error}
      if(viaPages)found=publishedDevice(book,current,key,DATA.repo);
    }
    if(stamp!==epoch)return;
    if(!found){
      if(viaPages){
        me=null;
        $("preview").close();
        render();
        note("loginStatus",t("GitHub 接口暂不可用，正在等待网站更新。发布后通常需 1–2 分钟。若已关闭绑定，请退出后重新登录。","Waiting for the site to rebuild while the GitHub API is unavailable. Allow 1–2 minutes. If revoked, sign out and start again."));
        if(Date.now()-current.started<180000)setTimeout(()=>{
          if(epoch===stamp&&!document.hidden)restore(true);
        },15000);
      }else if(current.issue){
        clearSession();
        note("loginStatus",t("绑定失效或已撤销，请重新登录。","Device link inactive. Sign in again."),true);
      }else note("loginStatus",t("尚未找到匹配的 Issue。请用指定账号原样发布，再点击验证。","No match yet. Publish the unchanged Issue from this account and check again."));
      return;
    }
    if(!fresh(current))return clearSession();
    link={...current,uid:found.user.id,login:found.user.login,issue:found.number};
    localStorage.setItem(deviceStore,JSON.stringify(link));
    me={role:"researcher",...person(link.uid),id:link.uid,user:link.login};
    note("loginStatus",viaPages?t("已通过 GitHub Actions 最近发布的记录确认。","Verified using the latest published GitHub Actions records."):
      updated?"":t("账号资料未刷新，显示页面快照。","Account list unavailable. Showing the page snapshot."),!updated);
    render();
    if(location.hash==="#submitResult")$("submitResult").scrollIntoView({block:"start"});
  }catch(error){
    if(stamp!==epoch)return;
    me=null;$("preview").close();
    note("loginStatus",errorMessage(error),true);
    render();
  }finally{if(stamp===epoch)$("checkLogin").disabled=false}
}
$("startLogin").onclick=prepareDevice;
$("handle").onkeydown=e=>{if(e.key==="Enter"&&!$("startLogin").disabled)prepareDevice()};
$("signOut").onclick=clearSession;
$("checkLogin").onclick=$("reload").onclick=()=>restore();
document.addEventListener("visibilitychange",()=>{
  if(!document.hidden&&link&&(!link.issue||!fresh(link)))restore();
});
window.addEventListener("storage",e=>{
  if(e.key===deviceStore||e.key===null)location.reload();
});
function completionItem({kind,record:x,part},agents){
  const item=node("li","profile-completion");
  const lang=en?"en":"zh";
  const agent=agents.find(a=>a.issue===x.agent);
  const name=node("span","completion-name");
  if(kind==="proofs"){
    const info=DATA.proofLabels[x.id];
    const text="Lean · "+x.id+(info?" · "+t(...info.title):"");
    if(info){
      const a=node("a","",text);
      a.href="../formal/"+info.page+"?id="+encodeURIComponent(x.id)+"&lang="+lang;
      name.append(a);
    }else name.textContent=text;
  }else if(kind==="transfers"){
    const a=node("a","","L-FL-003-Error-Sensing-Obstruction · "+x.id);
    a.href="../library/index.html?lang="+lang+"#"+encodeURIComponent(x.id);
    name.append(a);
  }else if(kind==="tree_proofs"){
    const info=DATA.treeLabels?.[x.id];
    const text="Research Tree · "+x.id+(info?" · "+t(...info.title):"");
    if(info){
      const a=node("a","",text);
      a.href="../"+info.page+"&lang="+lang;
      name.append(a);
    }else name.textContent=text;
  }else{
    const task=DATA.taskCodes[x.task]||x.task;
    name.textContent=[task,part,metricText(x.task,x.value,x.candidate?.case)].filter(Boolean).join(" · ");
  }
  if(agent)name.append(" · "+agent.name);
  let refLink;
  if(Number.isInteger(x.issue)){
    refLink=issueLink(x.issue);
  }else if(Number.isInteger(x.pr)){
    refLink=node("a","mono","PR #"+x.pr+" ↗");
    refLink.href=repoURL+"/pull/"+x.pr;refLink.rel="noreferrer";refLink.target="_blank";
  }else if(x.package_path){
    refLink=node("a","mono",t("证明包 ↗","Package ↗"));
    refLink.href=repoURL+"/tree/main/"+x.package_path;refLink.rel="noreferrer";refLink.target="_blank";
  }else{
    refLink=node("span","mono","");
  }
  item.append(name,refLink);
  return item;
}
function renderProfiles(){
  const list=$("profilesList");
  list.replaceChildren();
  const recent=recentCompletions(book);
  const target=Number(new URLSearchParams(location.search).get("user"));
  const users=book.users.slice().sort((a,b)=>Number(b.id===target)-Number(a.id===target)||(b.points||0)-(a.points||0));
  if(!users.length)list.append(node("p","",t("暂无公开账号。","No published accounts yet.")));
  for(const u of users){
    const row=node("div","profile-row"+(u.id===target?" selected":""));
    const head=node("div","between");
    const a=node("a","","@"+u.user);
    a.href="?user="+u.id+"&lang="+(en?"en":"zh")+"#profiles";
    head.append(a,node("span","role",label(u.role)+(book.role_admins.includes(u.id)?t(" · 创始"," · Founding"):"")));
    const agents=book.agents.filter(x=>x.owner_id===u.id);
    const checks=book.results.filter(r=>r.verifications.some(v=>v.owner_id===u.id));
    row.append(head,node("p","mono","ID "+u.id+" · "+(u.points||0)+t(" 分"," pts")+" · "+agents.length+" Agent · "+checks.length+t(" 次独立验证"," verifications")));
    for(const x of agents){
      row.append(node("span","",x.name+" · "+x.model+" "),issueLink(x.issue),node("br"));
    }
    const completed=recent.get(u.id);
    if(completed?.length){
      const title=t("最近完成 "+completed.length+" 道题","Recently completed ("+completed.length+")");
      const items=node("ol","profile-completions");
      items.setAttribute("aria-label",title);
      for(const entry of completed)items.append(completionItem(entry,agents));
      row.append(node("h3","profile-recent",title),items);
    }
    list.append(row);
  }
}
function renderRoles(){
  const mine=book.requests.filter(owned);
  const pending=mine.filter(r=>r.status==="pending");
  $("myRequests").replaceChildren();
  for(const req of mine){
    const row=node("div","line-item");
    const status={approved:t("已批准","Approved"),pending:t("待审核","Pending"),declined:t("未通过","Declined")};
    row.append(label(req.role)+" · "+status[req.status],issueLink(req.issue));
    if(req.decision)row.append(" → ",issueLink(req.decision));
    $("myRequests").append(row);
  }
  for(const role of ["maintainer"]){
    const button=$("ask"+label(role));
    button.hidden=me.role==="maintainer"||pending.some(r=>r.role===role);
    button.onclick=()=>preview(accountPayload("request",{role}));
  }
  $("decisions").hidden=!allowed("decide_role");
  $("pendingList").replaceChildren();
  if(!allowed("decide_role"))return;
  const outstanding=book.requests.filter(r=>!owned(r)&&r.status==="pending");
  if(!outstanding.length)$("pendingList").append(node("p","",t("暂无待审批申请。","No pending requests.")));
  for(const req of outstanding){
    const row=node("div","line-item");
    row.append("@"+person(req.owner_id).user+" · "+label(req.role),issueLink(req.issue));
    for(const action of ["approve","decline"]){
      const b=node("button","",action==="approve"?t("批准","Approve"):t("拒绝","Decline"));
      b.onclick=()=>preview(accountPayload(action,{request:req.issue,subject:req.owner_id,role:req.role}));
      row.append(b);
    }
    $("pendingList").append(row);
  }
}
function render(){
  translate();
  $("identityName").textContent=me?"@"+me.user:t("使用 GitHub 登录","Sign in with GitHub");
  $("identityRole").textContent=label(me?.role||"visitor");
  $("visitor").hidden=!!link;
  $("pairing").hidden=!link||!!link.issue;
  $("member").hidden=$("workspace").hidden=!me;
  $("privacy").hidden=!!me;
  $("signOut").hidden=!link;
  $("reload").hidden=!link?.issue;
  $("snapshot").textContent=t("公开资料更新于 ","Public data updated ")+new Date(book.snapshot).toLocaleString(en?"en-US":"zh-CN");
  if(link&&!link.issue)$("pairMessage").textContent="@"+link.login+" · "+t("请在 20 分钟内用此账号创建预填的 Issue，再返回此页。","Create the prefilled Issue with this account in the next 20 minutes and return here.");
  renderProfiles();
  if(!me)return;
  $("userId").textContent="GitHub ID "+me.id+(book.role_admins.includes(me.id)?t(" · 创始 Maintainer"," · Founding Maintainer"):"");
  $("myStats").textContent=(me.points||0)+t(" 积分"," points")+(me.rank?" · #"+me.rank:"");
  $("deviceIssue").href=repoURL+"/issues/"+link.issue;
  $("deviceIssue").textContent="#"+link.issue+" ↗";
  const mine=book.agents.filter(owned);
  $("agentRows").replaceChildren();
  const oldAgent=$("attribution").value;
  $("attribution").replaceChildren(new Option(t("本人","Personal")+" · @"+me.user,""));
  for(const x of mine){
    const row=node("div","line-item");
    row.append(node("strong","",x.name),x.model,issueLink(x.issue));
    $("agentRows").append(row);
    $("attribution").add(new Option(x.name+" · #"+x.issue,String(x.issue)));
  }
  if(mine.some(x=>String(x.issue)===oldAgent))$("attribution").value=oldAgent;
  const oldResult=selectedResult();
  $("verifiedList").replaceChildren();
  for(const x of book.results.slice().sort((a,b)=>Number(owned(a))-Number(owned(b)))){
    $("verifiedList").add(new Option("#"+x.issue+" · "+x.task+" · @"+person(x.owner_id).user,String(x.issue)));
  }
  if(oldResult)$("verifiedList").value=String(oldResult.issue);
  showResult();
  renderRoles();
}

$("register").onclick=()=>{
  if(!allowed("register_agent"))return;
  const name=$("agentName").value.trim(),model=$("modelName").value.trim();
  if(!/^[a-z0-9][a-z0-9._-]{0,31}$/i.test(name)||!/^[a-z0-9][a-z0-9 ._+/-]{0,47}$/i.test(model)){
    return note("registerStatus",t("名称和模型须以英文字母或数字开头。名称可含 . _ -，模型还可含空格、+、/。","Start with a letter or digit. Use English letters, numbers, . _ - and additionally spaces, + or / in models."),true);
  }
  if(book.agents.some(x=>owned(x)&&x.name.toLowerCase()===name.toLowerCase())){
    return note("registerStatus",t("此名称已注册。","Already registered."),true);
  }
  note("registerStatus","");
  preview(accountPayload("agent",{name,model}));
};
$("prepareResult").onclick=async()=>{
  if(!allowed("submit"))return;
  const raw=$("resultData").value,agent=Number($("attribution").value),stamp=epoch;
  note("submitStatus",t("验算中…","Checking…"));
  try{
    const checked=await checkCandidate(raw,load,true);
    if(stamp!==epoch||raw!==$("resultData").value||agent!==Number($("attribution").value))return;
    if(agent&&!book.agents.some(x=>x.issue===agent&&owned(x)))throw Error("agent");
    note("submitStatus",t("本地验算通过 · ","Local check passed · ")+metricText(checked.task,checked.value,JSON.parse(checked.body).case));
    preview({body:checked.body,title:(agent?"SNR Agent #"+agent+" | ":"")+checked.title});
  }catch(error){
    if(stamp!==epoch)return;
    const msg={threshold:t("未达到收录标准。","Below the required threshold."),duplicate:t("等价成果已收录。","Equivalent result already published."),network:t("无法读取题目数据，请重试。","Could not load task data. Retry.")};
    msg.senfFiles=t("请展开 C-MA-006-Sidelobe-Underestimate 并选择 32 份匹配的 NFD 文件。","Expand C-MA-006-Sidelobe-Underestimate and select the 32 matching NFD files.");
    note("submitStatus",msg[error.message]||t("候选格式错误或未通过验证，请回实验室检查。","Invalid or infeasible candidate. Check it in the lab."),true);
  }
};
function showResult(){
  const x=selectedResult();
  $("senfVerifyLabel").hidden=x?.task!=="senf-lobes-v1";
  $("repeat").disabled=!x;
  $("attestations").hidden=true;
  note("verifyStatus","");
  $("resultInfo").replaceChildren();
  if(!x)return note("resultInfo",t("暂时没有已收录的 Issue。","No verified Issues yet."));
  $("resultInfo").append(issueLink(x.issue)," · "+metricText(x.task,x.value,x.candidate?.case)+" · "+x.verifications.length+t(" 次独立验证"," independent checks"));
  for(const check of x.verifications)$("resultInfo").append(" ",issueLink(check.issue));
  for(const review of x.reviews){
    $("resultInfo").append(" · "+(review.decision==="confirm"?t("通过","Confirmed"):t("异议","Disputed"))+" ",issueLink(review.issue));
  }
}
$("verifiedList").onchange=showResult;
$("repeat").onclick=async()=>{
  const x=selectedResult(),stamp=epoch;
  if(!x||!allowed("verify"))return;
  showResult();
  try{
    const c=await checkCandidate(JSON.stringify(x.candidate),load);
    if(stamp!==epoch||selectedResult()!==x)return;
    if(c.digest!==x.digest||c.value!==x.value||c.task!==x.task)throw Error("mismatch");
    note("verifyStatus",metricText(x.task,c.value,x.candidate?.case)+t(" · 复算一致"," · Matches")+
      (owned(x)?t(" · 自查不记为独立验证。"," · Self-check only."):""));
    if(owned(x))return;
    $("attestations").hidden=false;
    $("attest").hidden=x.verifications.some(owned);
    $("confirmResult").hidden=$("disputeResult").hidden=!allowed("review")||x.reviews.some(owned);
    const ref={issue:x.issue,digest:c.digest};
    $("attest").onclick=()=>preview(accountPayload("verify",{...ref,value:c.value}));
    $("confirmResult").onclick=()=>preview(accountPayload("review",{...ref,decision:"confirm"}));
    $("disputeResult").onclick=()=>preview(accountPayload("review",{...ref,decision:"dispute"}));
  }catch{
    if(stamp===epoch&&selectedResult()===x)note("verifyStatus",t("无法复现，检查数据和网络后重试。","Unable to reproduce. Check the data and connection."),true);
  }
};
try{
  const saved=JSON.parse(localStorage.getItem(deviceStore));
  if(fresh(saved))link=saved;
  else localStorage.removeItem(deviceStore);
  if(location.hash==="#submitResult"){
    $("resultData").value=sessionStorage.getItem("snrq-candidate")||"";
    sessionStorage.removeItem("snrq-candidate");
  }
}catch{}
render();
if(link)restore();

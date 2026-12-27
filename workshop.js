"use strict";
const params=new URLSearchParams(location.search);
const allProjects=[...DATA.projects,...DATA.treeNodes];
const project=id=>allProjects.find(x=>x.id===id);
const treeOf=id=>DATA.treeNodes.find(x=>x.id===id);
const treeThread=id=>DATA.threads.find(x=>x.target===id);
const person=id=>DATA.users.find(x=>x.id===id);
const selected=project(params.get("target"))?.id||"";
const roleName=r=>r[0].toUpperCase()+r.slice(1);
const can=permission=>!!me&&(DATA.permissions[me.role].includes(permission)||
  permission==="decide_role"&&DATA.role_admins.includes(me.id));
const fields={
  title:["题目","Title"],
  question:["要检验的具体命题或问题","Precise claim or question"],
  impact:["科学意义或将改变的工程决策","Scientific impact or engineering decision"],
  assumptions:["原始假设、适用范围与对照基准","Original assumptions, scope and baseline"],
  verification:["可复现的检验步骤、指标和通过条件","Reproducible test, metric and acceptance criteria"],
  sources:["论文、数据来源或推导依据","Papers, data or derivation"],
  change:["本版改动与理由","Rationale and changes in this version"]
};
const names={all:["全部","All"],suggestion:["建议","Suggestions"],draft:["草稿","Drafts"],
  review:["待评审","Review"],changes:["需修改","Changes"],ready:["待发布","Ready"],published:["已发布","Published"]};
let me=null,filter="all",editing=null,origin=null;
const titleOf=id=>{
  const p=project(id);
  return p?p.code+" · "+p.title[Number(en)]:t("新问题","New problem");
};
function link(text,url,external=false){
  const a=node("a","",text);
  a.href=url;
  if(external){a.target="_blank";a.rel="noopener noreferrer"}
  return a;
}
const issue=(r,label="#"+r.issue+" ↗")=>link(label,repoURL+"/issues/"+r.issue,true);
const credit=r=>link("@"+r.user,"https://github.com/"+r.user,true);
function button(text,fn,cls=""){
  const b=node("button",cls,text);
  b.type="button";b.onclick=fn;
  return b;
}
function show(title,message){
  $("dialogTitle").textContent=title;
  $("dialogNote").textContent=message;
  $("continue").hidden=true;
  $("dialogContent").replaceChildren();
  if(!$("wsDialog").open)$("wsDialog").showModal();
}
$("dismiss").onclick=()=>$("wsDialog").close();
function preview(action,data,account=false,expect=""){
  const post=account?accountPayload(action,data):{title:"SNR Workshop | "+action,body:JSON.stringify(data)};
  const {url,manual}=newIssue(DATA.repo,post);
  show(post.title,expect+" "+t("公开记录，请勿填写隐私信息。核对后原样创建 Issue，等待 Actions 重建并刷新。请另发修订，勿编辑旧记录。",
    "Public record. Remove private information. Submit the Issue unchanged, wait for Actions and refresh. Use a new revision for changes."));
  const box=node("textarea");
  box.readOnly=true;box.rows=7;box.value=post.body;box.onclick=()=>box.select();
  if(manual)$("dialogContent").append(node("p","",t("正文较长，请复制下框全文，粘贴到 GitHub 正文。","Copy the full text below into the GitHub Issue body.")));
  $("dialogContent").append(box);
  $("continue").href=url;$("continue").hidden=false;
}
function options(id,all=false){
  const select=$(id),value=select.options.length?select.value:null;
  select.replaceChildren();
  if(all)select.add(new Option(t("所有项目","All projects"),""));
  for(const key of ["new",...allProjects.map(p=>p.id)])select.add(new Option(titleOf(key),key));
  select.value=value??(selected||(all?"":"new"));
}
function review(thread,head){
  show(t("独立评审","Independent review")+" · #"+head.issue,
    t("核对原始假设、科学意义和可复现性。若参与过本题设计或有其他利益冲突，请回避。",
      "Check assumptions, significance and reproducibility. Recuse yourself if involved in the design or otherwise conflicted."));
  const reason=node("textarea");reason.rows=5;reason.maxLength=1000;
  reason.placeholder=t("写明判断依据或需要修改的地方","Explain the decision or required changes");
  const assessment=head.plan?treeReview(head.plan):null;
  const row=node("div","wsActions");
  for(const decision of ["changes","approve"]){
    row.append(button(decision==="approve"?t("同意","Approve"):t("要求修改","Request changes"),()=>{
      if(!reason.value.trim()){reason.focus();return}
      const data={issue:thread.issue,digest:head.digest,decision,reason:reason.value.trim()};
      if(assessment&&decision==="approve"){
        data.assessment=assessment();
        if(!data.assessment)return;
      }
      preview("review",data);
    }));
  }
  $("dialogContent").append(reason,row);
}
function versionView(v,i,total){
  const d=node("details");d.open=i===total-1;
  const summary=node("summary","", "v"+(i+1)+" · "+v.title+(v.publication?t(" · 已发布"," · Published"):""));
  const meta=node("div","wsActions");
  meta.append(t("起草","Drafted by"),credit(v),issue(v),node("code","",v.digest.slice(0,12)));
  d.append(summary,meta);
  if(v.plan)showTreeVersion(d,v.plan);
  for(const k of Object.keys(fields).slice(1))d.append(node("h3","",t(...fields[k])),node("p","wsText",v[k]));
  for(const r of v.reviews){
    const row=node("div","wsActions");
    row.append(r.decision==="approve"?t("同意","Approved by"):t("要求修改","Changes requested by"),credit(r),issue(r));
    d.append(row,node("p","wsText",r.reason));
    if(r.assessment)showAssessment(d,r.assessment);
  }
  if(v.publication){
    const row=node("div","wsActions");
    row.append(t("发布","Published by"),credit(v.publication),issue(v.publication));
    d.append(row);
  }
  return d;
}
function card(r){
  const box=node("article","wsRecord"),actions=node("div","wsActions");
  box.id="record-"+r.issue;
  const head=r.versions?.at(-1),tag=node("div","wsActions");
  tag.append(node("b","wsBadge",t(...names[r.status])),node("span","",titleOf(r.target)));
  if(project(r.target))tag.append(link(t("查看原题","Original project"),"../"+project(r.target).page));
  box.append(tag);
  actions.append(issue(r,t("在 GitHub 讨论","Discuss on GitHub")+" #"+r.issue+" ↗"));
  if(!head){
    box.append(node("p","wsText",r.text),credit(r));
    if(treeOf(r.target)?can("publish")&&!treeThread(r.target)&&treeOf(r.target).level<DATA.treeRules.max_depth:can("propose"))
      actions.append(button(t("采用建议起草","Draft with credit"),()=>edit(null,r)));
  }else{
    if(r.suggestion){
      const row=node("div","wsActions");
      row.append(t("建议来自","Suggested by"),credit(r.suggestion),issue(r.suggestion));
      box.append(row,node("p","wsText",r.suggestion.text));
    }
    r.versions.forEach((v,i)=>box.append(versionView(v,i,r.versions.length)));
    const contributor=r.versions.some(v=>v.owner_id===me?.id)||!!me&&r.suggestion?.owner_id===me.id;
    const independent=!contributor&&!head.reviews.some(v=>v.owner_id===me?.id);
    if(can(treeOf(r.target)?"publish":"propose"))actions.append(button(t("起草新版","Revise"),()=>edit(r)));
    if(contributor&&can("review"))actions.append(node("span","muted",t(
      "已参与本题设计，须由他人评审。","You contributed to this problem. Another person must review it.")));
    if(independent&&can("review")&&head.stage==="review"&&!head.publication)
      actions.append(button(t("评审本版","Review version"),()=>review(r,head)));
    if(independent&&can("publish")&&r.status==="ready")
      actions.append(button(t("发布题案","Publish specification"),()=>preview("publish",
        {issue:r.issue,digest:head.digest,approval:r.approval},false,
        t("归档后会永久保留本版。","This version will be permanently archived.")),"primary"));
  }
  box.append(actions);
  return box;
}
function renderQueue(){
  treeSelection();
  const list=[...DATA.suggestions.map(r=>({...r,status:"suggestion"})),...DATA.threads]
    .filter(r=>!$("target").value||r.target===$("target").value)
    .sort((a,b)=>(b.versions?.at(-1).issue||b.issue)-(a.versions?.at(-1).issue||a.issue));
  const matches=key=>list.filter(r=>key==="all"||r.status===key);
  $("filters").replaceChildren();
  for(const [key,label] of Object.entries(names)){
    const b=button(t(...label)+" "+matches(key).length,()=>{filter=key;renderQueue()});
    b.setAttribute("aria-pressed",String(key===filter));$("filters").append(b);
  }
  const rows=matches(filter);
  $("records").replaceChildren(...rows.map(card));
  if(!rows.length){
    const empty=node("div","wsEmpty");
    empty.append(node("p","",t("这里还没有匹配的记录。","No matching records yet.")),
      link(t("从一条建议开始 →","Start a discussion →"),"#suggest"));
    $("records").append(empty);
  }
}
$("target").onchange=()=>{
  filter="all";$("suggestTarget").value=$("target").value||"new";
  if($("editor").hidden&&!editing&&!origin)$("draftTarget").value=$("suggestTarget").value;
  renderQueue();
};
$("feedback").onsubmit=e=>{
  e.preventDefault();
  const text=$("suggestText").value.trim();
  if(text)preview("suggest",{target:$("suggestTarget").value,text});
};
function edit(thread=null,source=null){
  editing=thread;origin=source;
  $("editor").hidden=false;
  $("field-assumptions").placeholder="";
  $("draftTarget").disabled=!!thread||!!source;
  $("draftTarget").value=thread?.target||source?.target||$("target").value||"new";
  $("treePlan").dataset.parent="";
  for(const key in fields)$("field-"+key).value=key==="change"?"":thread?.versions.at(-1)[key]||"";
  renderEditor();
  if(treeOf($("draftTarget").value)&&!thread)$("useProject").click();
  $("editor").scrollIntoView();
}
function showProject(){
  const p=project($("draftTarget").value);
  $("useProject").hidden=$("seeProject").hidden=!p||!!editing;
  if(p)$("seeProject").href="../"+p.page;
  treeEditor(treeOf($("draftTarget").value));
}
$("draftTarget").onchange=showProject;
$("useProject").onclick=()=>{
  const p=project($("draftTarget").value),i=Number(en);
  if(!p||editing)return;
  const values={title:p.title[i],question:p.title[i],impact:p.contribution[i],
    verification:p.validation[i],sources:"SNR Quest · "+p.code+" · "+p.protocol};
  if(treeOf(p.id)){
    values.question=p.question[i];values.assumptions=p.scope[i];
    values.verification=p.split?p.split.assembly[i]:"";
    values.change=p.split?p.split.hardest[i]:"";
  }
  for(const [k,value] of Object.entries(values))$("field-"+k).value||=value;
  $("field-assumptions").placeholder=p.scope[i];
};
$("stopEdit").onclick=()=>{
  if(!confirm(t("关闭会丢弃未提交的内容，继续吗？","Discard unsent edits and close?")))return;
  editing=origin=null;
  $("editor").hidden=true;
  $("queue").scrollIntoView();
};
function renderEditor(){
  $("editorTitle").textContent=editing?t("修订题案","Revise problem")+" #"+editing.issue:t("起草题目","Draft a problem");
  $("editorHelp").textContent=!can("propose")?t("可预览表单。提交草稿需要登录受邀的 Planner 或 Maintainer 账号。",
    "Form preview. Sign in as a Planner or Maintainer to submit."):
    origin?"@"+origin.user+" · "+origin.text:t("草稿公开。送审创建新版本，旧版评审不沿用。","Drafts are public. Each revision needs fresh reviews.");
  for(const b of $("compose").querySelectorAll("button[value]"))b.disabled=!can("propose");
  for(const [k,title] of Object.entries(fields)){
    if(!$("field-"+k)){
      const label=node("label"),control=node(k==="title"?"input":"textarea");
      const caption=node("span");caption.id="caption-"+k;
      control.id="field-"+k;control.required=true;control.maxLength=DATA.limits[k];
      label.append(caption,control);$("fields").append(label);
    }
    $("caption-"+k).textContent=t(...title);
  }
  showProject();
}
$("startDraft").onclick=()=>{
  if($("editor").hidden)edit();
  else $("editor").scrollIntoView();
};
$("compose").onsubmit=e=>{
  e.preventDefault();if(!can("propose"))return;
  const body=editing?{issue:editing.issue,digest:editing.versions.at(-1).digest}:
    {target:$("draftTarget").value,suggestion:origin?.issue||0};
  body.stage=e.submitter?.value||"draft";
  const p=treeOf($("draftTarget").value);
  if(p){
    if(!can("publish")||p.level>=DATA.treeRules.max_depth||(!editing&&treeThread(p.id)))return;
    body.plan={basis:p.basis,children:readTreeDraft()};
  }
  for(const k in fields){
    const input=$("field-"+k);
    if(!input.value.trim()){input.focus();return}
    body[k]=input.value.trim();
  }
  preview(editing?"revise":"draft",body);
};
function renderInvites(){
  $("inviteForm").hidden=!can("decide_role");
  if(!me)note("inviteStatus",t("登录后可查看邀请权限。刚绑定的账号请等网站更新后刷新。","Sign in to manage invitations. For a new device, refresh after the next site build."));
  else if(!can("decide_role"))note("inviteStatus",t("只有创始 Maintainer 或其他 Maintainer 可发出邀请。","Only a Maintainer (including the Founding Maintainer) can issue invitations."));
  else note("inviteStatus","");
  $("inviteList").replaceChildren();
  for(const r of DATA.invites){
    const row=node("div","wsActions");
    const recipient=person(r.subject);
    row.append(link(recipient?"@"+recipient.user:"ID "+r.subject,"https://api.github.com/user/"+r.subject,true),
      roleName(r.role),issue(r),r.acceptance?t("已接受","Accepted"):t("待接受","Pending"));
    if(r.linked_issue)row.append(issue({issue:r.linked_issue}));
    if(r.acceptance)row.append(issue({issue:r.acceptance}));
    else{
      if(!me||r.subject===me.id)row.append(button(t("接受 Planner 邀请","Accept Planner invitation"),
        ()=>preview("accept",{invitation:r.issue,role:r.role},true,t("请使用受邀 GitHub 账号","Use the invited GitHub account")+" ID "+r.subject+".")));
      const url=new URL(location.href);
      url.search="?invite="+r.issue+"&lang="+(en?"en":"zh");url.hash="invites";
      row.append(link(t("邀请链接","Invitation link"),url.href));
    }
    if([r.issue,r.linked_issue].includes(Number(params.get("invite"))))row.classList.add("wsFocus");
    $("inviteList").append(row);
  }
  if(!DATA.invites.length)$("inviteList").append(node("p","",t("暂无邀请记录。","No invitations yet.")));
}
$("inviteForm").onsubmit=async e=>{
  e.preventDefault();if(!can("decide_role"))return;
  const login=$("login").value.trim().replace(/^@/,""),role="planner";
  note("inviteStatus",t("正在核对 GitHub 账号…","Checking GitHub account…"));
  try{
    if(!validLogin(login))throw Error();
    let user=DATA.users.find(u=>u.user===login.toLowerCase());
    if(!user){
      const res=await fetch("https://api.github.com/users/"+login,{credentials:"omit",redirect:"error"});
      const found=await res.json();
      if(!res.ok||found.type!=="User"||!goodId(found.id)||found.login.toLowerCase()!==login.toLowerCase())throw Error();
      user=found;
    }
    if(user.id===me.id||DATA.invites.some(i=>i.subject===user.id&&i.role===role))
      return note("inviteStatus",t("不能邀请自己或重复邀请。","No self-invitations or duplicate invitations."),true);
    note("inviteStatus","");
    preview("invite",{subject:user.id,role},true,"@"+login+" · ID "+user.id+" · "+roleName(role)+".");
  }catch{note("inviteStatus",t("无法核对账号。请检查用户名或稍后重试。","Could not verify the user. Check the login or try again later."),true)}
};
function render(){
  translate();
  if(me)$("wsUser").textContent="@"+me.user+" · "+roleName(me.role);
  for(const id of ["target","suggestTarget","draftTarget"])options(id,id==="target");
  renderQueue();renderInvites();renderEditor();
}
async function identify(){
  try{
    const binding=JSON.parse(localStorage.getItem(deviceStore));
    if(!binding?.issue||!fresh(binding))return;
    const found=publishedDevice(DATA,binding,await deviceKey(binding,DATA.repo),DATA.repo);
    if(found){me=person(found.user.id);render()}
  }catch{/* Public reading and GitHub-authenticated suggestions remain available. */}
}
render();
identify();

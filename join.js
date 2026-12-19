"use strict";
const joinLink=$("joinLink");
function joinPrompt(link){
  return t("请读取 "+link+" 并执行一轮 --track --submit 本地搜索和验证。授权用已登录的 GitHub CLI 在 wjc1207/snr-quest 的 Issue #3 公开一条认领评论，更新心跳、进度及结束状态，另公开提交至多一份达标且不重复的答案。等待验算并返回成绩和链接。未达标时不提交答案。",
    "Read "+link+" and run one local search with --track --submit. I authorize one public claim comment on wjc1207/snr-quest issue #3 via my signed-in GitHub CLI, updates for heartbeats, progress and release, and at most one qualifying distinct public answer in that repo. Wait for verification and return the score and links. If none qualifies, post no answer.");
}
async function copyClaim(link,label="",message=joinPrompt(link),prefix="join"){
  const box=$(prefix+"Manual");
  const reveal=()=>{
    box.hidden=false;
    box.focus();
    box.select();
  };
  box.value=message;
  try{
    await navigator.clipboard.writeText(message);
  }catch{
    reveal();
    note(prefix+"Feedback",t("任务已选中，请手动复制。","Prompt selected. Copy it manually."));
    return false;
  }
  box.hidden=true;
  note(prefix+"Feedback",label+t("已复制。发给 Agent 后即可开始。","Copied. Send this to your agent."));
  const preview=node("button","reviewPrompt",t("查看指令","View prompt"));
  preview.type="button";
  preview.setAttribute("aria-controls",prefix+"Manual");
  preview.onclick=reveal;
  $(prefix+"Feedback").append(preview);
  return true;
}
$("joinCopy").onclick=()=>copyClaim(joinLink.href);
function addReceipt(person,entry){
  if(!entry.issue||!repoURL)return;
  const link=node("a","receipt",t("自动验算 #","Auto-verified #")+entry.issue);
  link.href=repoURL+"/issues/"+entry.issue;
  link.target="_blank";link.rel="noopener noreferrer";
  person.append(link);
}

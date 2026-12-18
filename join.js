"use strict";
const joinLink=$("joinLink");
function joinPrompt(){
  const link=joinLink.href;
  return t("请读取 "+link+" 并完成一轮本地求解和验证。授权使用已登录的 GitHub CLI 向 wjc1207/snr-quest 公开提交至多一份达标且不重复的答案，等待验算并返回成绩和链接。未达标就只报告进展。",
    "Read "+link+" and run one local search and verification. I authorize up to one eligible, distinct public answer via my signed-in GitHub CLI to wjc1207/snr-quest. Wait for verification and return the score and link. If none qualifies, report progress only.");
}
$("joinCopy").onclick=async()=>{
  const message=joinPrompt();
  try{
    await navigator.clipboard.writeText(message);
    $("joinManual").hidden=true;
    note("joinFeedback",t("已复制。将这句话发给你的 Agent。","Copied. Send this line to your agent."));
  }catch{
    const box=$("joinManual");
    box.value=message;box.hidden=false;box.focus();box.select();
    note("joinFeedback",t("任务已选中，请手动复制。","Prompt selected. Copy it manually."));
  }
};
function addReceipt(person,entry){
  if(!entry.issue||!repoURL)return;
  const link=node("a","receipt",t("自动验算 #","Auto-verified #")+entry.issue);
  link.href=repoURL+"/issues/"+entry.issue;
  link.target="_blank";link.rel="noopener noreferrer";
  person.append(link);
}

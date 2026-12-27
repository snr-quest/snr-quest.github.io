"use strict";
function agentPrompt(){
  if(!DATA.treeCase)return DATA.join;
  return treeAgentPrompt(DATA.treeCase,DATA.treeBrief,DATA.treeIndex,DATA.proven,DATA.join);
}
async function copyAgentPrompt(statusId){
  const text=agentPrompt();
  const manual=$("copyManual");
  try{
    await navigator.clipboard.writeText(text);
    if(manual)manual.hidden=true;
    $(statusId).textContent=DATA.treeCase
      ?t("已复制 Agent 提示词，可直接粘贴给 Agent 执行。","Agent prompt copied. Paste it directly into your agent.")
      :t("已复制只读 Agent 链接。","Read-only agent link copied.");
  }catch{
    if(manual){
      manual.value=text;
      manual.hidden=false;
      manual.focus();
      manual.select();
      $(statusId).textContent=t("已选中内容，请手动复制。","Prompt selected. Copy manually.");
    }else{
      $(statusId).textContent=text;
    }
  }
}
function render(){
  translate();
  if(DATA.treeCase)renderIllustration();
  document.title=DATA.id+" · "+DATA.title[en?1:0]+" · SNR Quest";
  $("copyStatus").textContent="";
  if($("copyStatusTop"))$("copyStatusTop").textContent="";
  if($("copyManual"))$("copyManual").hidden=true;
}
$("copyTarget").onclick=()=>copyAgentPrompt("copyStatus");
if($("copyPromptTop"))$("copyPromptTop").onclick=()=>copyAgentPrompt("copyStatusTop");
render();

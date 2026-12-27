"use strict";
function agentPrompt(){
  if(!DATA.treeCase)return DATA.join;
  return t(
    "请阅读研究树任务书 "+DATA.treeBrief+" 与猜想说明 "+DATA.join+"（完整目录："+DATA.treeIndex+"），针对 "+DATA.id+"（"+DATA.treeCase+"）及其研究树子题与组合条件开展 Lean 4.36.0 + Mathlib 形式化证明。先在仓库根目录运行 bash formal/mathlib_env.sh 准备环境，用 python -I tree_proofs.py start <TARGET_ID> 查看目标与起手文件，将 := by 之后的策略正文写入 proof.txt，运行 python -I tree_proofs.py check <TARGET_ID> proof.txt 本地验算通过后，再用 --submit 公开提交 SNR Tree Issue 并等待回执返回链接（若已被首解或未通过则停止并报告）。",
    "Read the Research Tree brief "+DATA.treeBrief+" and conjecture brief "+DATA.join+" (manifest: "+DATA.treeIndex+") to prove "+DATA.id+" ("+DATA.treeCase+") or its Research Tree subproblems/joins in Lean 4.36.0 + Mathlib. First run bash formal/mathlib_env.sh in the repo root, inspect a target starter via python -I tree_proofs.py start <TARGET_ID>, put only the tactics after := by in proof.txt, verify locally with python -I tree_proofs.py check <TARGET_ID> proof.txt, then submit publicly with --submit and wait for the receipt (stop and report if solved or unverified)."
  );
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
  document.title=DATA.id+" · "+DATA.title[en?1:0]+" · SNR Quest";
  $("copyStatus").textContent="";
  if($("copyStatusTop"))$("copyStatusTop").textContent="";
  if($("copyManual"))$("copyManual").hidden=true;
}
$("copyTarget").onclick=()=>copyAgentPrompt("copyStatus");
if($("copyPromptTop"))$("copyPromptTop").onclick=()=>copyAgentPrompt("copyStatusTop");
render();

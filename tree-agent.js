"use strict";
// Use the same target and permission boundary on both the conjecture and task pages.
function treeAgentPrompt(id,brief,index,proven,context){
  const intro=t("请阅读 "+brief+"，在 "+index+" 核对 "+id+" 的验收状态和版本。","Read "+brief+" and check the status and basis of "+id+" in "+index+". ");
  const original=context?t("原题见 "+context+"。","Original problem at "+context+". "):"";
  if(proven)return intro+original+t("目标已验收，请解读现有证明，列明所用前提，不要重复投稿。",
    "This goal is verified. Explain the existing proof and its premises. Do not resubmit.");
  const check="python -I tree_proofs.py check "+id+" proof.txt";
  return intro+original+t(
    "仅尝试此目标的 Lean 4.36.0 + Mathlib 证明，保留原始定义和量词。运行 bash formal/mathlib_env.sh，再用 python -I tree_proofs.py start "+id+" 查看起手文件。把 := by 后的策略正文写入 proof.txt，运行 "+check+" 本地验算。若已验收、题目有变或验算失败，请停止并报告。仅当我已明确授权公开投稿且验算通过时，再为上述命令加 --submit，发布一次 GitHub Issue 并返回回执链接。否则只返回本地结果。",
    "Work only on this Lean 4.36.0 + Mathlib goal. Preserve all definitions and quantifiers. Run bash formal/mathlib_env.sh and python -I tree_proofs.py start "+id+". Put only tactics after := by in proof.txt. Check locally with "+check+". Stop and report if already solved, changed or unverified. Only with my explicit permission for public submission and a passing check, append --submit to that command once and return the GitHub Issue receipt. Otherwise return the local result."
  );
}

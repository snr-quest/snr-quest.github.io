function updateForm(){
  $("form").hidden=!ready;
  note("eligibility",$("message").textContent);
  if(!ready&&DATA.task!=="pilot64-v1"){
    $("eligibility").append(" "+t("上榜需要构造可行，达到或超过参考值，且与榜单和参考解不等价。以下变换只计一次。",
      "Submit a feasible construction matching or beating the reference, distinct from all listed entries. These transformations count once.")+" "+t(...DATA.equiv));
  }
  $("answer").value=ready?answer():"";
  $("newFile").hidden=!ready||!online;
}
async function copyValue(value,id,success){
  try{
    await navigator.clipboard.writeText(value);
    $("fallback").hidden=true;
    note(id,success);
  }catch{
    const field=id==="copyResult"?$("answer"):$("fallback");
    field.value=value; field.hidden=false; field.focus();field.select();
    note(field===$("answer")?id:"notice",t("内容已选中，请手动复制。","Text selected. Please copy manually."));
  }
}
$("task").onclick=()=>copyValue(agentTask(),"notice",t("已复制任务。请将求解包解压后交给 Agent。","Task copied. Give your agent the extracted kit."));
$("newFile").onclick=()=>{
  try{sessionStorage.setItem("snrq-candidate",answer())}catch{
    note("copyResult",t("浏览器无法暂存答案，请先复制。","Storage unavailable. Copy the answer first."),true);
    return false;
  }
};
$("prepare").onclick=()=>{
  $("submit").hidden=false;
  updateForm();
  $("submit").scrollIntoView({block:"nearest"});
  if(ready)$("copyAnswer").focus({preventScroll:true});
};
$("hideForm").onclick=()=>{$("submit").hidden=true;$("prepare").focus()};
$("copyAnswer").onclick=()=>{
  if(ready)copyValue(answer(),"copyResult",t("答案已复制。","Copied."));
};
$("import").onclick=()=>$("file").click();
$("save").onclick=()=>{
  if(!current)return;
  const blob=new Blob([answer()+"\n"],{type:"application/json"});
  const a=document.createElement("a");a.href=URL.createObjectURL(blob);a.download="answer.json";
  document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(a.href),1000);
};
if(repoURL){
  $("guide").hidden=false;
  $("guide").href=repoURL+"#contribute";
  $("spec").hidden=false;
  $("spec").href=repoURL+"/blob/main/"+(DATA.task==="pilot64-v1"?"":"problems/"+DATA.task+"/")+"TASK.md";
}
$("offline").hidden=online;
$("share").hidden=location.protocol==="file:";
document.querySelector('a[href="#method"]').onclick=()=>{$("method").open=true};

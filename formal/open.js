"use strict";
function render(){
  translate();
  document.title=DATA.id+" · "+DATA.title[en?1:0]+" · SNR Quest";
  $("copyStatus").textContent="";
}
$("copyTarget").onclick=async()=>{
  try{
    await navigator.clipboard.writeText(DATA.join);
    $("copyStatus").textContent=t("已复制只读 Agent 链接。","Read-only agent link copied.");
  }catch{
    $("copyStatus").textContent=DATA.join;
  }
};
render();

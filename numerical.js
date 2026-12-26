"use strict";
const groupButtons=Array.from(document.querySelectorAll("[data-group]"));
const groupSections=Array.from(document.querySelectorAll("[data-section]"));
function setGroup(name){
  const valid=groupSections.some(s=>s.dataset.section===name)?name:"all";
  for(const btn of groupButtons)btn.setAttribute("aria-pressed",String(btn.dataset.group===valid));
  for(const sec of groupSections)sec.hidden=valid!=="all"&&sec.dataset.section!==valid;
}
for(const btn of groupButtons)btn.onclick=()=>{
  setGroup(btn.dataset.group);
  if(location.protocol!=="file:"){
    const u=new URL(location.href);
    if(btn.dataset.group==="all")u.searchParams.delete("group");
    else u.searchParams.set("group",btn.dataset.group);
    history.replaceState(null,"",u);
  }
};
function syncGroup(){
  const q=new URLSearchParams(location.search).get("group")||location.hash.slice(1);
  if(q)setGroup(q);
}
function render(){
  translate();
}
render();
syncGroup();
window.addEventListener("hashchange",syncGroup);

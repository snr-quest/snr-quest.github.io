"use strict";
function render(){translate()}
render();
function legacy(){
  const hash=location.hash;
  if(hash.startsWith("#p=")||["#ranking","#method","#lab","#handoff","#submit","#details"].includes(hash)){
    const url=new URL("pilot64-v1/"+(location.protocol==="file:"?"index.html":""),location.href);
    url.search=location.search;url.hash=hash;
    location.replace(url.href);
  }
}
legacy();
window.addEventListener("hashchange",legacy);

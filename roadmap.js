"use strict";
const paths=Array.from(document.querySelectorAll(".rmRoute"));
const routeLinks=Array.from(document.querySelectorAll(".rmIndex a"));
function markPath(){
  const current=paths.filter(s=>s.getBoundingClientRect().top<Math.min(180,innerHeight*.33)).at(-1)||paths[0];
  for(const a of routeLinks){
    if(a.hash==="#"+current.id)a.setAttribute("aria-current","location");
    else a.removeAttribute("aria-current");
  }
}
function render(){translate();markPath()}
render();
window.addEventListener("scroll",markPath,{passive:true});
window.addEventListener("resize",markPath);
window.addEventListener("pageshow",markPath);

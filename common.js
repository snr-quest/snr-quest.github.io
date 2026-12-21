"use strict";
const $ = id=>document.getElementById(id);
const fmt = x=>x.toFixed(10);
const repoURL = DATA.repo ? "https://github.com/"+DATA.repo : "";
const online = Boolean(repoURL) && location.protocol!=="file:";
let en = !/^zh/i.test(navigator.language);
try {
  const saved=localStorage.getItem("snr-quest-lang");
  if(saved)en=saved==="en";
}catch{}
const requested=new URLSearchParams(location.search).get("lang");
if(["en","zh"].includes(requested))en=requested==="en";
function switchLanguage(){
  en=!en;
  if($("joinManual"))$("joinManual").hidden=true;
  if($("joinFeedback"))note("joinFeedback","");
  try{localStorage.setItem("snr-quest-lang",en?"en":"zh")}catch{}
  if(requested&&location.protocol!=="file:"){
    const u=new URL(location.href);u.searchParams.delete("lang");history.replaceState(null,"",u);
    for(const a of document.querySelectorAll("a[href]")){
      const dest=new URL(a.href);
      if(dest.origin===location.origin&&dest.searchParams.has("lang")){
        dest.searchParams.delete("lang");a.href=dest.href;
      }
    }
  }
  render();
}
function translate(){
  document.documentElement.lang=en?"en":"zh-CN";
  document.querySelectorAll("[data-en]").forEach(el=>{
    if(!el.dataset.zh)el.dataset.zh=el.textContent;
    el.textContent=t(el.dataset.zh,el.dataset.en);
  });
  $("lang").textContent=t("English","中文");
  const entry=$("accountLink");
  if(entry){
    let linked=false;
    try{
      const binding=JSON.parse(localStorage.getItem("snrq-device-v1"));
      linked=!!binding?.issue&&Date.now()-binding.started<30*86400000;
    }catch{}
    entry.textContent=linked?t("我的账号","Account"):t("登录","Sign in");
  }
}
$("lang").onclick=switchLanguage;
if(location.protocol!=="file:"){
  for(const a of document.querySelectorAll('a[href*="index.html"],a[href*="audits/"][href$=".html"],.labTabs a[href],.rmRoute a[href],.rmEvidence a[href],.rmAim a[href]')){
    const link=new URL(a.href);
    if(link.origin!==location.origin)continue;
    link.pathname=link.pathname.replace(/\/index\.html$/,"/");
    if(["zh","en"].includes(requested))link.searchParams.set("lang",requested);
    a.href=link.href;
  }
}
const t = (zh,english)=>en ? english : zh;
function node(tag, name, label=null) {
  const el=document.createElement(tag);
  if(name) el.className=name;
  if(label!==null) el.textContent=label;
  return el;
}
function note(id, text, bad=false) {
  $(id).textContent=text;
  $(id).classList.toggle("bad",bad);
}

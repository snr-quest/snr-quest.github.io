"use strict";
// Each branch groups projects by question. Lines do not imply proof dependencies.
const layout={
  beams:    ["#006451",[142,131],[76,57],[208,57],[142,193]],
  layers:   ["#874d00",[410,99],[338,36],[482,36],[489,161]],
  location: ["#135e96",[678,131],[612,57],[744,57],[678,193]],
  recovery: ["#6443a0",[179,352],[179,280],[109,411],[249,411]],
  design:   ["#a23f30",[615,352],[575,269],[705,275],[498,411],[615,411],[732,411]]
};
const atlas=DATA.atlas;
const allProjects=atlas.flatMap(path=>path.projects);
const totalVerified=projects=>projects.reduce((n,x)=>n+x.verified,0);
const mapItems=[];
let currentItem,paused=matchMedia("(prefers-reduced-motion: reduce)").matches;
function svgElement(parent,tag,attrs){
  const part=document.createElementNS("http://www.w3.org/2000/svg",tag);
  for(const [key,v] of Object.entries(attrs))part.setAttribute(key,v);
  parent.append(part);
  return part;
}
function place(item,[x,y]){
  item.style.left=x/8.2+"%";
  item.style.top=y/4.7+"%";
}
function buildMap(){
  note("pathCount",atlas.length);
  note("projectCount",allProjects.length);
  note("receiptCount",totalVerified(allProjects));
  atlas.forEach((path,index)=>{
    const [color,[x,y],...points]=layout[path.id];
    const branch=svgElement($("mapLines"),"g",{stroke:color});
    // Render a bundle of signal traces around each branch.
    const dx=x-389,dy=y-239,len=Math.hypot(dx,dy);
    for(let k=-7;k<=7;k++){
      let d="M389 239";
      for(let j=1;j<=48;j++){
        const a=j/48,offset=Math.sin(a*Math.PI)*(k*2.6*Math.cos(6*a)+9*Math.sin(5*a));
        d+="L"+(389+a*dx-dy/len*offset).toFixed(1)+" "+(239+a*dy+dx/len*offset).toFixed(1);
      }
      svgElement(branch,"path",{d,opacity:k===0 ? .65 : .21,"stroke-width":k===0?1.3:.85});
      if(!k){
        const pulse=svgElement(branch,"path",{d,pathLength:100,"stroke-width":2.8,"stroke-linecap":"round","class":"mapPulse"});
        pulse.style.animationDelay=(-index*.85)+"s";
      }
    }
    const group=node("div","mapCluster");
    group.style.setProperty("--route",color);
    $("mapButtons").append(group);
    function add(project,point){
      const btn=node("button",project?"mapProject":"mapGroup");
      btn.type="button";
      btn.setAttribute("aria-controls","mapQuestion mapWhy");
      place(btn,point);
      group.append(btn);
      const item={path,project,btn,group,branch,color};
      btn.onclick=()=>{
        selectItem(item);
        if(matchMedia("(max-width:960px)").matches)$("mapDetail").scrollIntoView({block:"nearest"});
      };
      if(project){
        btn.dataset.project=project.id;
        btn.classList.toggle("hasReceipt",!!project.verified);
        btn.append(node("span","mapPoint"),node("span","mapName",project.code));
      }
      mapItems.push(item);
    }
    add(null,[x,y]);
    path.projects.forEach((project,i)=>{
      const [u,v]=points[i];
      const curve="M"+x+" "+y+" Q"+(x+(u-x)*.76)+" "+(y+(v-y)*.35)+" "+u+" "+v;
      svgElement(branch,"path",{d:curve,"stroke-width":1.25,opacity:.62});
      svgElement(branch,"circle",{cx:u,cy:v,r:28,"stroke-dasharray":"1 5","stroke-width":2,opacity:.56});
      add(project,points[i]);
    });
  });
  currentItem=mapItems.find(i=>i.project);
}
function mapURL(path,view){
  if(location.protocol!=="file:")path=path.replace(/index\.html$/,"");
  const params=new URLSearchParams({lang:en?"en":"zh"});
  if(view)params.set("view",view);
  return path+"?"+params;
}
function selectItem(item){
  currentItem=item;
  const {project,path,group,branch,color}=item;
  for(const other of mapItems){
    other.btn.setAttribute("aria-pressed",String(other===item));
    other.group.classList.toggle("currentRoute",other.group===group);
    other.branch.classList.toggle("currentRoute",other.branch===branch);
  }
  $("atlas").style.setProperty("--active",color);
  const count=project?project.verified:totalVerified(path.projects);
  note("mapCode",project?project.code:t(...path.name));
  const practice=project?.practice?t("练习 · ","Practice · "):"";
  note("mapCount",practice+t(count+" 份已验算提交",count+" verified")+((project?.includes_history||(!project&&path.id==="location"))?t("（含历史）"," incl. archive"):""));
  note("mapQuestion",t(...(project?project.title:path.question)));
  note("mapWhy",t(...(project?project.why:path.goal)));
  const evidence=$("mapEvidence");
  evidence.replaceChildren();
  if(project?.recent.length&&repoURL){
    evidence.append(t("已验算","Verified"));
    for(const number of project.recent){
      const link=node("a","","#"+number);
      link.href=repoURL+"/issues/"+number;
      link.target="_blank";
      link.rel="noopener noreferrer";
      evidence.append(link);
    }
    if(count>project.recent.length)evidence.append("+"+(count-project.recent.length));
  }
  $("mapHuman").parentElement.hidden=!project;
  if(project){
    $("mapHuman").href=mapURL(project.page,"humans");
    $("mapAgent").href=mapURL(project.page,"agents");
  }
  $("mapPath").href=mapURL("roadmap/index.html")+"#"+path.id;
  note("mapPath",t("查看路线 · "+path.name[0],"Explore "+path.name[1])+" →");
}
function motion(){
  $("atlas").classList.toggle("isPaused",paused);
  const action=paused?t("播放动画","Play motion"):t("暂停动画","Pause motion");
  $("mapMotion").setAttribute("aria-label",action);
  $("mapMotion").title=action;
  note("mapMotion",paused?"▶":"Ⅱ");
}
$("mapMotion").onclick=()=>{paused=!paused;motion()};
function render(){
  translate();
  for(const {project,path,btn} of mapItems){
    if(!project)btn.textContent=t(...path.name);
    btn.title=t(...(project?project.title:path.question));
    btn.setAttribute("aria-label",(project?project.code:t(...path.name))+" · "+btn.title);
  }
  selectItem(currentItem);
  motion();
}
buildMap();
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

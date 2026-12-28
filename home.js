"use strict";
// Branch structure and node positions are loaded from DATA.atlas and DATA.atlasMeta (atlas.json).
const atlas=DATA.atlas;
const atlasMeta=DATA.atlasMeta||{canvas:{width:820,height:470},core:{x:389,y:239,radius:66},layout:{node_radius:28}};
const allProjects=atlas.flatMap(path=>path.projects);
const allConjectures=atlas.flatMap(path=>path.conjectures||[]);
const totalVerified=projects=>projects.reduce((n,x)=>n+(x.verified||0),0);
const mapItems=[];
let currentItem,paused=matchMedia("(prefers-reduced-motion: reduce)").matches;
function svgElement(parent,tag,attrs){
  const part=document.createElementNS("http://www.w3.org/2000/svg",tag);
  for(const [key,v] of Object.entries(attrs))part.setAttribute(key,v);
  parent.append(part);
  return part;
}
function place(item,[x,y]){
  item.style.left=x/(atlasMeta.canvas.width/100)+"%";
  item.style.top=y/(atlasMeta.canvas.height/100)+"%";
}
function buildMap(){
  const {canvas,core}=atlasMeta;
  const nodeRadius=atlasMeta.layout?.node_radius||28;
  if($("mapSvg"))$("mapSvg").setAttribute("viewBox","0 0 "+canvas.width+" "+canvas.height);
  if($("mapCoreGroup"))$("mapCoreGroup").setAttribute("transform","translate("+core.x+" "+core.y+")");
  note("pathCount",atlas.length);
  note("projectCount",allProjects.length);
  note("conjectureCount",allConjectures.length);
  note("receiptCount",totalVerified([...allProjects,...allConjectures]));
  atlas.forEach((path,index)=>{
    const color=path.color;
    const [x,y]=path.anchor;
    const branch=svgElement($("mapLines"),"g",{stroke:color});
    // Render a bundle of signal traces around each branch.
    const dx=x-core.x,dy=y-core.y,len=Math.hypot(dx,dy)||1;
    for(let k=-7;k<=7;k++){
      let d="M"+core.x+" "+core.y;
      for(let j=1;j<=48;j++){
        const a=j/48,offset=Math.sin(a*Math.PI)*(k*2.6*Math.cos(6*a)+9*Math.sin(5*a));
        d+="L"+(core.x+a*dx-dy/len*offset).toFixed(1)+" "+(core.y+a*dy+dx/len*offset).toFixed(1);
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
        btn.classList.toggle("isConjecture",!!project.conjecture);
        btn.append(node("span","mapPoint"),node("span","mapName",project.code));
      }
      mapItems.push(item);
    }
    add(null,[x,y]);
    [...path.projects,...(path.conjectures||[])].forEach((project,i)=>{
      const [u,v]=project.pos||[x+48*Math.cos(i),y+48*Math.sin(i)];
      const curve="M"+x+" "+y+" Q"+(x+(u-x)*.76)+" "+(y+(v-y)*.35)+" "+u+" "+v;
      const edge=svgElement(branch,"path",{d:curve,"stroke-width":1.25,opacity:.62});
      if(project.conjecture)edge.setAttribute("stroke-dasharray","4 4");
      svgElement(branch,"circle",{cx:u,cy:v,r:nodeRadius,"stroke-dasharray":"1 5","stroke-width":2,opacity:.56});
      add(project,[u,v]);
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
  const isConjecture=!!project?.conjecture;
  const count=project?(project.verified||0):totalVerified([...path.projects,...(path.conjectures||[])]);
  note("mapCode",project?(project.full_code||project.code):t(...path.name));
  const tree=project?.research_tree;
  if(tree){
    const score=project.proven?t("原题已证","Root verified"):t("原题首解 "+project.points+" 分","Root · "+project.points+" pts");
    const count=tree.verified_targets+"/"+tree.total_targets;
    note("mapCount",score+t(" · 已证目标 "+count," · "+count+" goals verified"));
  }else if(isConjecture){
    note("mapCount",t("开放 Lean 猜想 · 未设积分","Open Lean conjecture · Unscored"));
  }else{
    const practice=project?.practice?t("练习 · ","Practice · "):"";
    note("mapCount",practice+t(count+" 份已验算提交",count+" verified")+((project?.includes_history||(!project&&path.id==="location"))?t("（含历史）"," incl. archive"):""));
  }
  note("mapQuestion",t(...(project?project.title:path.question)));
  note("mapWhy",t(...(project?project.why:path.goal)));
  const evidence=$("mapEvidence");
  evidence.replaceChildren();
  if(project?.recent?.length&&repoURL){
    evidence.append(t("已验算","Verified"));
    for(const number of project.recent){
      const link=node("a","","#"+number);
      link.href=repoURL+"/issues/"+number;
      link.target="_blank";
      link.rel="noopener noreferrer";
      evidence.append(link);
    }
    if(count>project.recent.length)evidence.append("+"+(count-project.recent.length));
  }else if(isConjecture&&project.formula){
    evidence.append(node("code","mapFormula",project.formula));
  }
  $("mapHuman").parentElement.hidden=!project;
  if(project){
    $("mapHuman").href=isConjecture?mapURL(project.page)+"#humans":mapURL(project.page,"humans");
    $("mapAgent").href=isConjecture?mapURL(project.page)+"#agents":mapURL(project.page,"agents");
  }
  const isFormal=isConjecture||(project&&["mw-v1","crb-v1","es-v1","cd-v1"].includes(project.id));
  const numGroup=path.id==="design"?"constructions":path.id==="recovery"?"recovery":"audits";
  $("mapPath").href=isFormal?(mapURL("formalization/index.html")+(isConjecture?"&group=conjectures":"")):mapURL("numerical/index.html")+"&group="+numGroup;
  note("mapPath",isConjecture?t("浏览开放 Lean 猜想 →","Browse open conjectures →"):isFormal?t("浏览形式化题目 →","Browse formalization →"):t("浏览数值验证同类题目 →","Browse "+path.name[1]+" →"));
  if(tree){
    $("mapPath").href=tree.page+"&lang="+(en?"en":"zh");
    note("mapPath",t("查看研究树与证明 →","Explore tree & proofs →"));
  }
}
function motion(){
  $("atlas").classList.toggle("isPaused",paused);
  const action=paused?t("播放动画","Play motion"):t("暂停动画","Pause motion");
  $("mapMotion").setAttribute("aria-label",action);
  $("mapMotion").title=action;
  note("mapMotion",paused?"▶":"Ⅱ");
}
$("mapMotion").onclick=()=>{paused=!paused;motion()};
const num=n=>n.toLocaleString("en-US");
const measure=(task,n)=>task==="pilot64-v1"?n.toFixed(10):num(n);
const when=sec=>new Date(sec*1000).toLocaleString(en?"en-GB":"zh-CN",{month:"short",day:"numeric",hour:"2-digit",minute:"2-digit",second:"2-digit",hour12:false});
function githubLink(text,path){
  const a=node("a","",text);
  a.href="https://github.com/@SNR_REPO@/"+path;
  a.rel="noopener noreferrer";a.target="_blank";
  return a;
}
function showPeople(){
  const list=$("people");
  if(!list)return;
  const ranking=DATA.ranking||[],problems=DATA.problems||[];
  const opened=new Set(Array.from(list.querySelectorAll("details[open]"),el=>el.dataset.user));
  list.replaceChildren();
  note("homeContributorCount",num(ranking.length));
  if(!ranking.length)list.append(node("p","empty",t("暂无计分成果。","No scored contributions yet.")));
  for(const person of ranking){
    const group=node("details","earner");
    group.dataset.user=person.user;
    group.open=opened.has(person.user);
    const summary=node("summary");
    const who=node("span","who");
    const b=person.breakdown;
    who.append(node("b","","@"+person.user+(person.role?" · "+person.role:"")),
      node("small","creditSummary",t("原创 ","Original ")+b.original+" · "+t("复用 ","Reuse ")+b.reuse+
        " · "+t("入门练习 ","Warmup ")+b.warmup));
    summary.append(node("span","rank","#"+person.rank),who,node("strong","",person.points+t(" 分"," pts")));
    group.append(summary);
    if(person.owner_id){
      const profile=node("a","deskShortcut",t("个人资料和 Agent →","Profile and agents →"));
      profile.href="account/index.html?user="+person.owner_id+"&lang="+t("zh","en")+"#profiles";
      group.append(profile);
    }
    for(const a of person.awards){
      const item=node("div","award");
      const label=a.tier==="reuse"?t("复用","Reuse"):a.tier==="original"?t("原创","Original"):t("入门","Warmup");
      const refs=node("span","");
      if(a.tier==="reuse"){
        a.upstream.forEach((id,i)=>refs.append(githubLink(id+" ","issues/"+a.upstream_issues[i])));
        refs.append(" → ",githubLink(a.lemma+" ↗","issues/"+a.downstream));
      }else{
        const p=problems.find(row=>row.task===a.task);
        const text=a.lemma||(p?t(...p.title)+" · "+measure(p.task,a.value):a.task);
        refs.append(githubLink(text+" ↗",a.source));
      }
      item.append(node("strong","awardKind",label),refs,node("b","","+"+a.points));
      group.append(item);
    }
    list.append(group);
  }
  if(DATA.snapshot&&$("homePublished")){
    note("homePublished",t("榜单更新于 ","Scores as of ")+when(Date.parse(DATA.snapshot)/1000));
  }
}
function render(){
  translate();
  for(const {project,path,btn} of mapItems){
    if(!project)btn.textContent=t(...path.name);
    btn.title=t(...(project?project.title:path.question));
    btn.setAttribute("aria-label",(project?(project.full_code||project.code):t(...path.name))+" · "+btn.title);
  }
  selectItem(currentItem);
  motion();
  showPeople();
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

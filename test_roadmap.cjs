"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs");
const read=f=>fs.readFileSync("_site/"+f,"utf8");
const json=f=>JSON.parse(read(f));
const catalog=json("problems.json");
const book=json(catalog.roadmap);
assert.ok(!fs.existsSync("_site/roadmap/index.html"));
const ids=book.projects.map(x=>x.id);
const registered=[...catalog.problems,...catalog.audits,...catalog.signal_processing,...catalog.formalizations];
assert.deepEqual([...ids].sort(),[...registered.map(r=>r.task||r.project),"del16-w68-v1"].sort());
assert.equal(new Set(ids).size,ids.length);
assert.ok(!read("index.html").includes("rmHome"));
// The homepage must reflect the same catalog and verified Issues as the detailed roadmap.
const home=read("index.html");
const {atlas,atlasMeta,ranking}=JSON.parse(home.match(/<script>const DATA=(.*?);<\/script>/)[1]);
const atlasFile=json(catalog.atlas);
assert.equal(catalog.atlas,"atlas.json");
assert.deepEqual(atlasFile.paths,atlas);
assert.deepEqual({canvas:atlasFile.canvas,core:atlasFile.core,layout:atlasFile.layout},atlasMeta);
assert.ok(!fs.readFileSync("home.js","utf8").includes("const layout="));
const allMapNodes=[];
const receipts=json("receipts.json");
const tree=json("tree/index.json");
const verified=Object.keys(receipts).filter(id=>receipts[id].status==="verified");
assert.deepEqual(atlas.map(p=>p.id),book.paths.map(p=>p.id));
assert.deepEqual(atlas.flatMap(p=>p.projects.map(r=>r.id)),ids);
let total=0,pkgTotal=0;
for(const path of atlas){
  assert.match(path.color,/^#[0-9a-f]{6}$/i,path.id);
  assert.equal(path.anchor.length,2,path.id);
  for(const project of path.projects){
    const target=book.projects.find(p=>p.id===project.id);
    assert.equal(target.path,path.id);
    assert.equal(target.page,project.page);
    assert.equal(project.full_code,target.code);
    assert.equal(project.code,target.code.split("-").slice(0,3).join("-"));
    assert.match(project.code,/^(?:C-(?:SD|MA|SP)|L-FL)-\d{3}[A-Z]?$/);
    assert.equal(project.pos.length,2,project.id);
    allMapNodes.push(project);
    assert.deepEqual(target.title,project.title);
    const archived={"crb-design-v2":"crb-array-v1","nf-design-v2":"nf-assumptions-v1"}[project.id];
    const issues=verified.filter(n=>receipts[n].task===project.id||archived&&receipts[n].task===archived||
      project.id==="es-v1"&&["fl003-transfer-v1","fl003-transfer-v2"].includes(receipts[n].task)).map(Number).sort((a,b)=>b-a);
    assert.equal(project.verified,issues.length);
    assert.deepEqual(project.recent,issues.slice(0,4));
    total+=project.verified;
  }
  for(const conj of path.conjectures||[]){
    assert.equal(conj.pos.length,2,conj.id);
    const issues=verified.filter(n=>receipts[n].task==="tree-v1"&&conj.research_tree&&
      receipts[n].id.split("-").slice(0,2).join("-")===conj.research_tree.root).map(Number).sort((a,b)=>b-a);
    const pkgCount=conj.research_tree?Object.values(tree.proof_targets).filter(pt=>pt.root===conj.research_tree.root&&pt.proof&&pt.proof.issue==null).length:0;
    assert.equal(conj.verified,issues.length+pkgCount,conj.id);
    assert.deepEqual(conj.recent,issues.slice(0,4));
    total+=conj.verified;
    pkgTotal+=pkgCount;
    allMapNodes.push(conj);
  }
}
for(const node of allMapNodes){
  const [x,y]=node.pos;
  assert.ok(x>=atlasMeta.layout.margin.x&&x<=atlasMeta.canvas.width-atlasMeta.layout.margin.x,node.id);
  assert.ok(y>=atlasMeta.layout.margin.y&&y<=atlasMeta.canvas.height-atlasMeta.layout.margin.y,node.id);
  assert.ok(Math.hypot(x-atlasMeta.core.x,y-atlasMeta.core.y)>=atlasMeta.core.radius+32,node.id);
}
for(let i=0;i<allMapNodes.length;i++){
  for(let j=i+1;j<allMapNodes.length;j++){
    const a=allMapNodes[i].pos,b=allMapNodes[j].pos;
    assert.ok(Math.hypot(a[0]-b[0],a[1]-b[1])>=70,`${allMapNodes[i].id} vs ${allMapNodes[j].id}`);
  }
}
assert.equal(total,verified.length+pkgTotal);
function bilingual(row,keys){
  for(const key of keys){
    assert.equal(row[key].length,2,key);
    assert.match(row[key][0],/\p{Script=Han}/u,key);
    assert.match(row[key][1],/[A-Za-z]/,key);
  }
}
for(const path of book.paths){
  bilingual(path,["name","question","goal","open_question"]);
  assert.ok(book.projects.some(r=>r.path===path.id));
}
for(const r of book.projects){
  bilingual(r,["title","background","contribution","scope","action","validation"]);
  assert.ok(book.paths.some(p=>r.path===p.id),r.id);
  assert.ok(ids.includes(r.related)&&r.related!==r.id,r.id);
  const html=read(r.page);
  assert.doesNotMatch(html,/<!--research-brief-->/);
  const isFormal=catalog.formalizations.some(p=>p.project===r.id);
  assert.ok(html.includes('href="../'+(isFormal?'formalization/index.html':'numerical/index.html')+'"'),r.id);
  for(const audience of ["Humans","Agents"]){
    assert.ok(html.includes('aria-controls="for'+audience+'"'));
    assert.equal(html.split('id="for'+audience+'"').length,2,r.id);
  }
  for(const f of [r.board,r.protocol,r.join]){
    assert.ok(html.includes('href="../'+f+'"'),f);
    assert.ok(read(f).trim(),f);
  }
  const data=json(r.board);
  if(isFormal){
    assert.ok(html.includes('id="rmLemma"')&&html.includes('id="rmSelected"'));
    for(const task of data.tasks){
      assert.ok(data.groups[task.group]);
      assert.ok(read("formal/"+task.prompt).includes(task.id));
    }
  }
}
const scan=json("audits/senf.json").records;
if(scan.length){
  const {gap,main,issue}=book.example;
  assert.ok(scan.some(x=>x.issue===issue&&x.case===book.example.case&&x.value/1000===gap&&x.main_error_db===main));
  assert.equal(gap,Math.max(...scan.map(x=>x.value))/1000);
}else{
  assert.equal(book.example,null);
}
assert.deepEqual(book.discoveries.map(d=>d.id),["C-CD-001-Robust-Focusing","C-CD-002-Two-Output-Sector","C-CD-003-Three-Output-Sector","L-CD-004-RF-Chain-Gap","L-CD-005-Sampling-Phase-Transition","L-CD-006-Async-Timing-Correction","L-CD-007-Eigenfilter-Training-Law","L-CD-008-MiLAC-Rigidity","L-CD-009-ISAC-Reference-Bits","L-CD-010-AIR-LLM-Calibration"]);
for(const d of book.discoveries){
  bilingual(d,["title","summary","status"]);
  assert.ok(read(d.page).trim()&&read(d.manifest).trim()&&read(d.join).trim(),d.id);
}
assert.deepEqual(Object.keys(catalog.taxonomy),["numerical","formal"]);
assert.equal(catalog.taxonomy.numerical.page,"numerical/");
assert.equal(catalog.taxonomy.formal.page,"formalization/");
assert.equal(catalog.taxonomy.numerical.groups.length,4);
assert.equal(catalog.taxonomy.formal.groups.length,4);
for(const pillar of Object.values(catalog.taxonomy)){
  bilingual(pillar,["title"]);
  for(const g of pillar.groups){
    bilingual(g,["title"]);
    assert.ok(g.items.length>=1,g.id);
  }
}
for(const token of ['class="home-link"','numerical/index.html','formalization/index.html','workshop/index.html','desk/index.html'])
  assert.ok(home.includes(token),token);
assert.ok(!home.includes('class="roadmap-link"'));
assert.ok(!home.includes('class="library-link"'));
assert.ok(!home.includes('id="problems"'));
assert.ok(!home.includes('href="#guideHome"'));
const openTargets=catalog.discoveries.filter(d=>d.kind==="lean_conjecture");
const formalGroups=catalog.taxonomy.formal.groups;
assert.deepEqual(formalGroups.find(g=>g.id==="conjectures").items,openTargets.map(d=>d.id));
assert.equal(openTargets.length,7);
assert.ok(!home.includes('class="openRoutes"'));
assert.ok(home.includes('id="conjectureCount"'));
const libTargets=json("library/index.json").discoveries;
const mapConjectures=atlas.flatMap(p=>p.conjectures||[]);
assert.deepEqual(mapConjectures.map(c=>c.id).sort(),openTargets.map(d=>d.id).sort());
for(const d of openTargets){
  const spec=libTargets.find(x=>x.id===d.id);
  const branch=atlas.find(p=>p.id===spec.path);
  const node=branch&&branch.conjectures.find(c=>c.id===d.id);
  assert.ok(node,d.id);
  assert.equal(node.full_code,d.id);
  assert.equal(node.code,d.id.split("-").slice(0,3).join("-"));
  assert.equal(node.page,d.page);
  assert.equal(node.conjecture,true);
  assert.equal(node.points,d.points);
  assert.equal(node.proven,d.proven);
  assert.deepEqual(node.research_tree,d.research_tree??null);
  const entry=json("roadmap.json").discoveries.find(row=>row.id===d.id);
  assert.deepEqual(entry.research_tree,d.research_tree);
  assert.equal(entry.points,d.points);
  bilingual(node,["title","why"]);
}
const atlasPos=home.indexOf('id="atlas"'),contribPos=home.indexOf('id="contributors"'),guidePos=home.indexOf('id="guideHome"');
assert.ok(atlasPos>0&&contribPos>atlasPos&&guidePos>contribPos);
assert.deepEqual(ranking,json("desk.json").ranking);
const libPage=read("library/index.html");
for(const token of ['../formalization/index.html','../signal/index.html','../signal/energy.html','id="LR01"','id="leanCode"','id="flow"','id="helpRate"','id="entries"'])
  assert.ok(libPage.includes(token),token);
for(const legacy of ['id="CD-001"','id="CD-002"','id="CD-003"','id="C-CD-001-Robust-Focusing"','id="C-CD-002-Two-Output-Sector"','id="C-CD-003-Three-Output-Sector"'])
  assert.ok(!libPage.includes(legacy),legacy);
const deskHeader=read("desk/index.html").match(/<header>[\s\S]*?<\/header>/)[0];
assert.ok(!deskHeader.includes('href="#contributors"'));
const numPage=read("numerical/index.html");
for(const g of ["constructions","audits","recovery","conjectures"])
  assert.ok(numPage.includes('data-group="'+g+'"')&&numPage.includes('data-section="'+g+'"'),g);
for(const link of ["../array27-v1/index.html","../labs451-v1/index.html","../del16-v1/index.html","../branches/index.html","../pilot64-v1/index.html",
                   "../audits/airy.html","../audits/senf.html","../audits/assumptions.html","../audits/crb.html","../audits/index.html","../audits/ris.html","../audits/practice.html",
                   "../signal/energy.html","../signal/index.html","../discovery/three.html","../discovery/sector.html","../discovery/index.html"])
  assert.ok(numPage.includes(link),link);
const formalPage=read("formalization/index.html");
const formalCount=formalGroups.reduce((sum,g)=>sum+g.items.length,0);
assert.ok(formalPage.includes(`All (${formalCount})`)&&formalPage.includes(`全部 (${formalCount})`));
assert.ok(formalPage.includes(`Open conjectures (${openTargets.length})`)&&formalPage.includes(`开放猜想 (${openTargets.length})`));
for(const d of openTargets){
  assert.ok(formalPage.includes('href="../'+d.page+'"'),d.id);
  assert.ok(!numPage.includes('href="../'+d.page+'"'),d.id);
}
for(const g of ["community","reuse","reference","conjectures"])
  assert.ok(formalPage.includes('data-group="'+g+'"')&&formalPage.includes('data-section="'+g+'"'),g);
for(const link of ["../formal/index.html","../formal/crb.html","../formal/sensing.html","../formal/edges.html","../library/index.html#LR01","../formal/focusing.html","../formal/sensing.html#method","../discovery/sector.html#review","../formal/chains.html","../formal/sampling.html"])
  assert.ok(formalPage.includes(link),link);
console.log("Taxonomy:",book.paths.length,"paths,",ids.length,"bilingual projects and numerical/formalization hubs checked.");

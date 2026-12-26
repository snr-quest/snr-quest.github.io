"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs");
const read=f=>fs.readFileSync("_site/"+f,"utf8");
const json=f=>JSON.parse(read(f));
const catalog=json("problems.json");
const book=json(catalog.roadmap);
const overview=read("roadmap/index.html");
const ids=book.projects.map(x=>x.id);
const registered=[...catalog.problems,...catalog.audits,...catalog.signal_processing,...catalog.formalizations];
assert.deepEqual([...ids].sort(),[...registered.map(r=>r.task||r.project),"del16-w68-v1"].sort());
assert.equal(new Set(ids).size,ids.length);
assert.match(read("index.html"),/class="btn primary rmHome" href="roadmap\/index.html"/);
// The homepage must reflect the same catalog and verified Issues as the detailed roadmap.
const home=read("index.html");
const {atlas}=JSON.parse(home.match(/<script>const DATA=(.*?);<\/script>/)[1]);
const receipts=json("receipts.json");
const verified=Object.keys(receipts).filter(id=>receipts[id].status==="verified");
assert.deepEqual(atlas.map(p=>p.id),book.paths.map(p=>p.id));
assert.deepEqual(atlas.flatMap(p=>p.projects.map(r=>r.id)),ids);
let total=0;
for(const path of atlas){
  for(const project of path.projects){
    const target=book.projects.find(p=>p.id===project.id);
    assert.equal(target.path,path.id);
    assert.equal(target.page,project.page);
    assert.deepEqual(target.title,project.title);
    const archived={"crb-design-v2":"crb-array-v1","nf-design-v2":"nf-assumptions-v1"}[project.id];
    const issues=verified.filter(n=>receipts[n].task===project.id||archived&&receipts[n].task===archived||
      project.id==="es-v1"&&["fl003-transfer-v1","fl003-transfer-v2"].includes(receipts[n].task)).map(Number).sort((a,b)=>b-a);
    assert.equal(project.verified,issues.length);
    assert.deepEqual(project.recent,issues.slice(0,4));
    total+=project.verified;
  }
}
assert.equal(total,verified.length);
assert.equal((overview.match(/class="rmOpen"/g)||[]).length,ids.length);
assert.ok(overview.includes('href="../roadmap.json"'));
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
  assert.ok(overview.includes('id="'+path.id+'"'));
}
for(const r of book.projects){
  bilingual(r,["title","background","contribution","scope","action","validation"]);
  assert.ok(book.paths.some(p=>r.path===p.id),r.id);
  assert.ok(ids.includes(r.related)&&r.related!==r.id,r.id);
  const html=read(r.page);
  assert.doesNotMatch(html,/<!--research-brief-->/);
  assert.ok(html.includes('href="../roadmap/index.html#'+r.path+'"'));
  for(const audience of ["Humans","Agents"]){
    assert.ok(overview.includes('href="../'+r.page+'?view='+audience.toLowerCase()+'"'));
    assert.ok(html.includes('aria-controls="for'+audience+'"'));
    assert.equal(html.split('id="for'+audience+'"').length,2,r.id);
  }
  for(const f of [r.board,r.protocol,r.join]){
    assert.ok(html.includes('href="../'+f+'"'),f);
    assert.ok(read(f).trim(),f);
  }
  const data=json(r.board);
  if(catalog.formalizations.some(p=>p.project===r.id)){
    assert.ok(html.includes('id="rmLemma"')&&html.includes('id="rmSelected"'));
    for(const task of data.tasks){
      assert.ok(data.groups[task.group]);
      assert.ok(read("formal/"+task.prompt).includes(task.id));
    }
  }
}
const scan=json("audits/senf.json").records;
if(scan.length){
  const {gap,main,issue,url}=book.example;
  assert.ok(scan.some(x=>x.issue===issue&&x.case===book.example.case&&x.value/1000===gap&&x.main_error_db===main));
  assert.equal(gap,Math.max(...scan.map(x=>x.value))/1000);
  assert.ok(overview.includes(url)&&overview.includes(gap.toFixed(3))&&overview.includes(main.toFixed(3)));
}else{
  assert.equal(book.example,null);
  assert.ok(!overview.includes('class="rmEvidence"'));
}
console.log("Roadmap:",book.paths.length,"paths,",ids.length,"bilingual projects and all local resources checked.");

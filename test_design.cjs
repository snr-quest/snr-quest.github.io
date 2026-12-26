"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs");
const {designCheck}=require("./design-check.js"),{parseSession}=require("./sessions.js");
const read=p=>fs.readFileSync("_site/"+p,"utf8"),json=p=>JSON.parse(read(p));
const desk=json("desk.json"),catalog=json("problems.json"),receipts=json("receipts.json");
for(const page of ["crb","assumptions"]){
  const task=page==="crb"?"crb-design-v2":"nf-design-v2";
  const link=catalog.audits.find(r=>r.task===task);
  const book=json(link.board),stat=page==="crb"?desk.array_audit:desk.assumptions;
  assert.equal(book.cases.length,page==="crb"?3:6);
  assert.equal(book.metric,"reference_information_loss_ppm");
  assert.equal(book.records.length,stat.entries);
  assert.equal(book.history.length,stat.archived);
  assert.equal(book.history.length,json(book.archive).records.length);
  assert.ok(read(link.join).includes("--task "+task+" --case auto"));
  assert.ok(read(link.protocol).includes("44,352,165"));
  for(const row of book.cases){
    assert.deepEqual(designCheck(row.reference),row.baseline);
    assert.equal(row.floor,row.baseline.value);
    assert.equal(json(row.spec).task,task);
    assert.ok(read(row.prompt).includes("--case "+row.id+" --trials"));
    const claim={body:"SNRQ1 | "+task+" | design "+row.claim+" | 0/64 | running",user:{login:"agent1"},id:99,
      updated_at:"2026-12-19T00:00:00Z",issue_url:"https://api.github.com/repos/"+catalog.repo+"/issues/3"};
    assert.equal(parseSession(claim,catalog.repo,3).seed,row.id);
    for(const bad of [{a:[]},{case:"G32"},{range100:0},{sin10000:7501},{sin10000:true}])
      assert.throws(()=>designCheck({...row.reference,...bad}));
    let best=row.floor;
    for(const r of book.records.filter(r=>r.case===row.id)){
      const result=designCheck(r.candidate);
      for(const k of Object.keys(result))assert.deepEqual(r[k],result[k]);
      assert.ok(r.value>best);best=r.value;
      assert.equal(receipts[r.issue].digest,r.digest);
    }
    assert.equal(row.best?.value??row.floor,best);
  }
  if(page==="assumptions"){
    assert.equal(book.paired_grid.length,8);
    for(const row of book.paired_grid){
      const a=designCheck({task,case:"A"+row.band,range100:row.range100,sin10000:row.sin10000});
      assert.equal(a.value,row.a_loss);
      assert.equal(a.peer_value,row.w_loss);
      assert.equal(a.diff,row.diff);
    }
  }
}
console.log("All nine design cases and verified optima replayed");

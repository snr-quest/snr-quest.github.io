"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs");
const {parseSession}=require("./sessions.js");
const read=f=>fs.readFileSync("_site/"+f,"utf8");
const data=f=>JSON.parse(read(f));
const catalog=data("problems.json"),report=data("desk.json"),receipts=data("receipts.json");
const entry=catalog.formalizations.find(p=>p.project==="cd-v1");
assert.ok(entry);
const lab=data(entry.manifest);
assert.equal(lab.tasks.length,16);
assert.equal(lab.groups.length,4);
assert.equal(report.cd_lab.entries,lab.contributions.length);
assert.deepEqual(lab.contributions,data("accounts.json").proofs.filter(x=>x.task===lab.project));
assert.match(read(entry.join),/start auto --project cd-v1/);
assert.match(read(entry.join),/formal\/chains\.html/);
assert.match(read(entry.join),/formal\/sampling\.html/);
assert.match(read("formal/"+lab.example),/#print axioms EdgesExample\.sq_nonneg/);
for(const page of ["index.html","formalization/index.html","formal/index.html","formal/crb.html","formal/sensing.html","formal/chains.html","formal/sampling.html",entry.page]){
  assert.ok(read(page).includes("edges.html"),page);
  assert.doesNotMatch(read(page),/@SNR_REPO@|@JOIN_URL@|__ED__|__ED_TOTAL__|__ED_PROOFS__/);
}
for(const t of lab.tasks){
  const source=read("formal/"+t.starter),prompt=read("formal/"+t.prompt);
  assert.ok(source.includes(t.statement+"\n  skip"));
  assert.ok(source.includes("#print axioms EdgesStd."+t.id));
  assert.equal(data("formal/tasks/"+t.id+".json").project,lab.project);
  assert.ok(prompt.includes("start "+t.id+" --project cd-v1"));
  assert.ok(prompt.includes("formal/WirelessMathlib/ConjectureEdges.lean"));
  assert.doesNotMatch(prompt,/@SNR_SITE@|__CONTEXT__/);
  if(t.result){
    assert.equal(receipts[t.result.issue].status,"verified");
    assert.ok(read("formal/proofs/"+t.id+".lean").includes(t.statement));
  }
}
const item={user:{login:"user1"},id:6,updated_at:"2026-12-27T00:00:00Z",
  issue_url:"https://api.github.com/repos/"+catalog.repo+"/issues/3"};
const parse=s=>parseSession({...item,body:"SNRQ1 | cd-v1 | "+s+" | 0/1 | running"},catalog.repo,3);
assert.equal(parse("lemma 1").seed,"ED01");
assert.equal(parse("lemma 16").seed,"ED16");
for(const s of ["lemma 17","lemma 0","case 1","seed 1"])assert.equal(parse(s),null);
console.log("L-FL-005-Conjecture-Prerequisite-Lemmas prerequisite lemma prompts, tasks, claims and attribution passed");

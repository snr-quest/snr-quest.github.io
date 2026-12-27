"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs");
const {crbCheck}=require("./crb-check.js");
const {parseSession}=require("./sessions.js");
const read=f=>fs.readFileSync("_site/"+f,"utf8");
const data=f=>JSON.parse(read(f));
const catalog=data("problems.json");
const accounts=data("accounts.json"),report=data("desk.json");
const receipts=data("receipts.json");
const listing=catalog.formalizations.find(p=>p.project==="crb-v1");
const lab=data(listing.manifest);
const audit=data("audits/crb-v1.json");
assert.ok(audit.archived);
assert.equal(lab.tasks.length,12);
assert.equal(report.crb_lab.entries,lab.contributions.length);
assert.equal(report.array_audit.archived,audit.records.length);
assert.deepEqual(lab.contributions,accounts.proofs.filter(x=>x.task===lab.project));
assert.match(read(listing.join),/start auto --project crb-v1/);
assert.match(read(listing.page),/audits\/crb.html/);
for(const t of lab.tasks){
  const source=read("formal/"+t.starter);
  assert.ok(source.includes(t.statement+"\n  skip"));
  assert.ok(source.includes("#print axioms Estimation."+t.id));
  assert.ok(read("formal/"+t.prompt).includes("start "+t.id+" --project crb-v1"));
  if(t.result){
    assert.equal(receipts[t.result.issue].status,"verified");
    assert.ok(read("formal/proofs/"+t.id+".lean").includes(t.statement));
  }
}
for(const row of audit.tracks){
  const x=row.reference;
  const result=crbCheck(x);
  assert.equal(result.ppm,row.floor);
  assert.ok(result.quadratic[0]<result.quadratic[1]);
  assert.ok(result.spherical[1]<result.spherical[0]);
  assert.ok(crbCheck({...x,a:x.b,b:x.a}).ppm<0);
  for(const bad of [{...x,a:x.a.slice(1)},{...x,b:[0,...x.b.slice(0,11)]},{...x,distance:31},{...x,user:2}]){
    assert.throws(()=>crbCheck(bad));
  }
  let last=row.floor;
  for(const record of audit.records.filter(t=>t.distance===row.distance)){
    assert.equal(crbCheck(record.candidate).ppm,record.value);
    assert.equal(receipts[record.issue].digest,record.digest);
    assert.ok(record.value>last);
    last=record.value;
  }
  assert.equal(last,row.best?.value??row.floor);
}
const item={user:{login:"user1"},id:6,updated_at:"2026-12-19T00:00:00Z",
  issue_url:"https://api.github.com/repos/"+catalog.repo+"/issues/3"};
const parse=body=>parseSession({...item,body:"SNRQ1 | "+body+" | 0/1 | running"},catalog.repo,3);
assert.equal(parse("crb-v1 | lemma 12").seed,"CR12");
assert.equal(parse("crb-array-v1 | seed 123").seed,123);
assert.equal(parse("crb-v1 | lemma 13"),null);
assert.equal(parse("crb-array-v1 | lemma 1"),null);
console.log("L-FL-002-Near-Field-CRB and C-MA-003-Quadratic-Wavefront-Loss manifests, interval scores, proof attribution and claims passed");

"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs");
const {assumptionCheck,nfInfo,nfVariance}=require("./assumption-check.js");
const {parseSession}=require("./sessions.js");
const read=path=>fs.readFileSync("_site/"+path,"utf8");
const data=path=>JSON.parse(read(path));
const catalog=data("problems.json");
const link=catalog.audits.find(row=>row.task==="nf-assumptions-v1");
const book=data(link.board),desk=data("desk.json"),receipts=data("receipts.json");
const account=data("accounts.json");
assert.equal(book.cases.length,16);
assert.equal(fs.readdirSync("_site/audits/assumptions").filter(f=>f.endsWith(".json")).length,16);
assert.equal(fs.readdirSync("_site/audits/tasks").filter(f=>f.endsWith(".json")).length,180);
assert.notEqual(data("audits/tasks/A32.json").task,book.task);
assert.equal(data("audits/assumptions/A32.json").task,book.task);
assert.equal(book.points,0);
assert.equal(desk.assumptions.entries,book.records.length);
assert.equal(desk.assumptions.tracks,book.cases.filter(c=>c.best).length);
assert.ok(read(link.page).includes("Assumption Audit"));
assert.ok(read(link.join).includes("--case auto"));
const item={user:{login:"alice"},id:17,updated_at:"2026-12-19T00:00:00Z",
  issue_url:"https://api.github.com/repos/"+catalog.repo+"/issues/3"};
const session=body=>parseSession({...item,body:"SNRQ1 | nf-assumptions-v1 | "+body+" | 0/5000 | running"},catalog.repo,3);
for(const row of book.cases){
  const id=row.id,obj=row.reference;
  assert.equal(session("study "+row.claim).seed,id);
  assert.equal(data(row.spec).id,id);
  assert.ok(read(row.prompt).includes("--case "+id+" --trials"));
  const result=assumptionCheck(obj);
  assert.equal(result.ppm,row.floor);
  assert.equal(result.rows.length,2*row.distances.length);
  assert.ok(result.rows.every((r,i)=>i%2?r.b<r.a:r.a<r.b));
  assert.ok(assumptionCheck({...obj,a:obj.b,b:obj.a}).ppm<0);
  assert.equal(assumptionCheck({...obj,a:obj.b}).ppm,0);
  let best=row.floor;
  for(const record of book.records.filter(r=>r.case===id)){
    const check=assumptionCheck(record.candidate);
    assert.equal(check.ppm,record.value);
    assert.deepEqual(check.gaps,record.gaps);
    assert.ok(record.value>best);
    best=record.value;
    assert.equal(receipts[record.issue].digest,record.digest);
    assert.ok(account.results.some(x=>x.issue===record.issue&&x.owner_id===record.owner_id));
  }
  assert.equal(best,row.best?.value??row.floor);
}
for(const s of ["study 0","study 17","seed 1","audit 3"])assert.equal(session(s),null);
const example=book.cases[0].reference;
for(const bad of [{...example,a:example.a.slice(1)},{...example,b:example.b.slice().reverse()},
                  {...example,owner_id:1},{...example,case:"W31"},{...example,task:"other"}]){
  assert.throws(()=>assumptionCheck(bad));
}
for(const r of [32,64,128]){
  for(const a of [book.demo.a,book.demo.b]){
    const free=nfInfo(a,r,"free"),control=nfInfo(a,r,"control");
    assert.equal(free[0]*control[1],free[1]*control[0]);
  }
}
assert.ok(Math.abs(nfVariance(nfInfo(book.demo.b,32,"decay"))*1e6-472.098209)<1e-5);
console.log("MA-004 case files, controls, claims and integer replay passed");

"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs");
const {parseSession,sessionView}=require("./sessions.js");
const catalog=require("./_site/problems.json");
const book=require("./_site/"+catalog.formalization.manifest);
const report=require("./_site/desk.json");
const accounts=require("./_site/accounts.json");
const receipts=require("./_site/receipts.json");
assert.equal(book.project,"mw-v1");
assert.equal(book.tasks.length,18);
assert.equal(book.contributions.length,report.formal.entries);
assert.deepEqual(book.contributions,accounts.proofs.filter(x=>x.task===book.project));
for(const task of book.tasks){
  const input="./_site/formal/";
  const raw=fs.readFileSync(input+task.starter,"utf8");
  assert.ok(raw.includes(task.statement+"\n  skip"));
  assert.ok(raw.includes("#print axioms Microwave."+task.id));
  assert.ok(fs.readFileSync(input+task.prompt,"utf8").includes("Statement "+task.id+"\n"));
  if(task.result){
    const r=task.result;
    assert.equal(receipts[r.issue].status,"verified");
    assert.equal(receipts[r.issue].digest,r.digest);
    assert.equal(receipts[r.issue].owner_id,r.owner_id);
    assert.ok(fs.existsSync(input+"proofs/"+task.id+".lean"));
  }
}
const repo="snr-quest/snr-quest.github.io";
const row={user:{login:"alice"},id:11,updated_at:"2026-12-19T00:00:00Z",
   issue_url:"https://api.github.com/repos/"+repo+"/issues/3",
   body:"SNRQ1 | mw-v1 | lemma 18 | 0/1 | running"};
const parsed=parseSession(row,repo,3);
assert.equal(parsed.seed,"MW18");
for(const bad of ["lemma 0","lemma 19","seed 2","case 1"])
  assert.equal(parseSession({...row,body:row.body.replace("lemma 18",bad)},repo,3),null);
assert.equal(sessionView([parsed,{...parsed,id:12}],parsed.updated,300).count,1);
assert.equal(sessionView([parsed],parsed.updated+300,300).count,0);
console.log("Formalization Lab manifest, proof files, attribution and claims passed");

"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs");
const {parseSession}=require("./sessions.js");
const read=f=>fs.readFileSync("_site/"+f,"utf8");
const data=f=>JSON.parse(read(f));
const catalog=data("problems.json"),report=data("desk.json"),receipts=data("receipts.json");
const entry=catalog.formalizations.find(p=>p.project==="es-v1");
const lab=data(entry.manifest),sp=data("signal/sp-001.json");
assert.equal(sp.formalization,entry.manifest);
assert.equal(lab.tasks.length,28);
assert.equal(lab.groups.length,7);
assert.equal(report.es_lab.entries,lab.contributions.length);
assert.deepEqual(lab.contributions,data("accounts.json").proofs.filter(x=>x.task===lab.project));
assert.match(read(entry.join),/start auto --project es-v1/);
assert.match(read(entry.join),/signal\/THM3\.zh\.md/);
assert.match(read("formal/"+lab.example),/#print axioms ErrorSensing\.no_continuous_decoder/);
assert.ok(read(entry.page).includes("actions/workflows/"+lab.reference_workflow));
for(const page of ["index.html","signal/index.html","formal/index.html","formal/crb.html",entry.page]){
  assert.ok(read(page).includes("sensing.html"));
  assert.doesNotMatch(read(page),/@SNR_REPO@|@JOIN_URL@|__ES__|__ES_TOTAL__|__ES_PROOFS__/);
}
assert.equal(lab.reference_modules.length,4);
for(const file of lab.reference_modules){
  assert.ok(read(entry.page).includes('href="'+file+'"'));
  assert.equal(read("formal/"+file).trim(),fs.readFileSync("formal/"+file,"utf8").replaceAll("\r\n","\n").trim());
}
for(const t of lab.tasks){
  const source=read("formal/"+t.starter),prompt=read("formal/"+t.prompt);
  assert.ok(source.includes(t.statement+"\n  skip"));
  assert.ok(source.includes("#print axioms Sensing."+t.id));
  assert.equal(data("formal/tasks/"+t.id+".json").project,lab.project);
  assert.ok(prompt.includes("start "+t.id+" --project es-v1"));
  assert.ok(prompt.includes("formal/WirelessMathlib/ErrorSensing.lean"));
  assert.doesNotMatch(prompt,/@SNR_SITE@|__CONTEXT__/);
  const ref=t.reference;
  assert.ok(lab.reference_modules.includes(ref.file));
  assert.ok(read("formal/"+ref.file).split("\n")[ref.line-1].startsWith("theorem "+ref.theorem+" "));
  assert.ok(prompt.includes(ref.url));
  assert.ok(ref.url.endsWith("/formal/"+ref.file+"#L"+ref.line));
  if(t.result){
    assert.equal(receipts[t.result.issue].status,"verified");
    assert.ok(read("formal/proofs/"+t.id+".lean").includes(t.statement));
  }
}
const item={user:{login:"user1"},id:6,updated_at:"2026-12-19T00:00:00Z",
  issue_url:"https://api.github.com/repos/"+catalog.repo+"/issues/3"};
const parse=s=>parseSession({...item,body:"SNRQ1 | es-v1 | "+s+" | 0/1 | running"},catalog.repo,3);
assert.equal(parse("lemma 1").seed,"ES01");
assert.equal(parse("lemma 16").seed,"ES16");
assert.equal(parse("lemma 28").seed,"ES28");
for(const s of ["lemma 29","lemma 0","case 1","seed 1"])assert.equal(parse(s),null);
console.log("L-FL-003-Error-Sensing-Obstruction reference, prompts, tasks, claims and attribution passed");

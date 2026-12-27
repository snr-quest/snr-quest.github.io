"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),vm=require("node:vm");
const {webcrypto}=require("node:crypto");
const {parseSession}=require("./sessions.js");
const read=f=>fs.readFileSync("_site/"+f,"utf8");
const load=f=>JSON.parse(read(f));
const catalog=load("problems.json"),task=catalog.audits.find(a=>a.task==="senf-lobes-v1");
const book=load(task.board),desk=load("desk.json"),receipts=load("receipts.json"),account=load("accounts.json");
const files=Object.keys(book.sha256).map(name=>{
  const buf=fs.readFileSync(".senf-cache/"+name);
  return {name,size:buf.length,arrayBuffer:async()=>buf};
});
const context=vm.createContext({crypto:webcrypto,TextDecoder,TextEncoder,document:{getElementById:()=>({files})}});
vm.runInContext(fs.readFileSync("senf-check.js","utf8")+"\n"+fs.readFileSync("account-check.js","utf8"),context);
(async()=>{
  assert.equal(book.points,0);
  assert.equal(files.length,32);
  assert.equal(book.cases.length,4);
  assert.equal(book.records.length,desk.senf.entries);
  assert.ok(read(task.page).includes("C-MA-006-Sidelobe-Underestimate")&&read(task.join).includes("--case auto"));
  assert.ok(read("index.html").includes(task.page)&&read("audits/index.html").includes("senf.html"));
  assert.ok(!fs.readdirSync("_site",{recursive:true}).some(f=>f.endsWith(".nfd")));
  const ports=await context.senfRead(files,book.sha256);
  await assert.rejects(context.senfRead(files.slice(1),book.sha256));
  await assert.rejects(context.senfRead(files,{}));
  for(const row of book.cases){
    const item={id:1,user:{login:"example"},updated_at:"2026-12-20T00:00:00Z",
      issue_url:"https://api.github.com/repos/"+catalog.repo+"/issues/3",
      body:"SNRQ1 | "+book.task+" | focus "+row.claim+" | 0/32 | running"};
    assert.equal(parseSession(item,catalog.repo,3).seed,row.id);
    assert.ok(read(row.prompt).includes("--case "+row.id+" --trials"));
    const uniform={task:book.task,case:row.id,amps:Array(32).fill(1)};
    const check=context.senfCheck(uniform,ports);
    assert.equal(row.control.value,check.value);
    assert.equal(row.control.peak,check.peak);
    assert.deepEqual(JSON.parse(JSON.stringify(check.sector_db)),row.control.sector_db);
    for(const field of ["senf","scalar"]){
      assert.equal(check[field].length,421);
      for(let i=0;i<421;i++)assert.ok(Math.abs(check[field][i]-row.control[field][i])<0.000501);
    }
    let best=row.floor;
    for(const r of book.records.filter(r=>r.case===row.id)){
      const checked=context.senfCheck(r.candidate,ports);
      assert.ok(checked.main_ok&&checked.value>best);
      assert.equal(checked.value,r.value);
      assert.equal(checked.peak,r.peak);
      assert.deepEqual(JSON.parse(JSON.stringify(checked.sector_db)),r.sector_db);
      assert.equal(receipts[r.issue].digest,r.digest);
      assert.equal(receipts[r.issue].status,"verified");
      assert.ok(account.results.some(a=>a.issue===r.issue&&a.owner_id===r.owner_id));
      const result=await context.checkCandidate(JSON.stringify(r.candidate),load);
      assert.equal(result.digest,r.digest);
      assert.equal(result.value,r.value);
      best=r.value;
    }
    assert.equal(row.best?.value??row.floor,best);
  }
  const example=book.cases.at(-1).example,witness=example.candidate;
  assert.equal(example.value,9175);
  await assert.rejects(context.checkCandidate(JSON.stringify(witness),load,true),/threshold/);
  const simulated=load("audits/senf.json");
  simulated.cases.at(-1).floor=3995;
  const proof=await context.checkCandidate(JSON.stringify(witness),()=>simulated,false);
  assert.equal(proof.value,9175);
  assert.ok(proof.title.startsWith("SNR SENF | senf-lobes-v1 | F45 | "));
  assert.throws(()=>context.senfCheck({...witness,amps:Array(32).fill(2)},ports));
  assert.throws(()=>context.senfCheck({...witness,owner_id:1},ports));
  console.log("SENF: raw field cross-check, four profiles, witness, records and receipts passed");
})().catch(error=>{console.error(error);process.exitCode=1});

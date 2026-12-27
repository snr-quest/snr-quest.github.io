"use strict";
const fs=require("node:fs"),vm=require("node:vm"),assert=require("node:assert/strict");
const {webcrypto}=require("node:crypto");
const {parseSession}=require("./sessions.js");
const read=f=>fs.readFileSync("_site/"+f,"utf8"),load=f=>JSON.parse(read(f));
const catalog=load("problems.json"),task=catalog.signal_processing.find(a=>a.id==="C-SP-001-Error-Sensing-Collision");
const book=load(task.board),desk=load("desk.json").signal;
const account=load("accounts.json"),receipts=load("receipts.json");
const ctx=vm.createContext({crypto:webcrypto,TextEncoder});
vm.runInContext(["sensing-check","account-check"].map(f=>fs.readFileSync(f+".js","utf8")).join("\n"),ctx);
const js=x=>JSON.parse(JSON.stringify(x));
(async()=>{

  assert.equal(book.task,"error-sensing-v2");
  assert.equal(task.task,book.task);
  for(const f of ["index.html","numerical/index.html","formal/sensing.html","library/index.html"])
    assert.ok(read(f).includes('signal/index.html'));
  assert.ok(read("signal/energy.html").includes('index.html'));
  for(const [role,f] of Object.entries({auto:book.join,...book.roles})){
    assert.ok(read(f).includes("--role "+role)&&read(f).includes(book.revision));
  }
  assert.ok(read(task.protocol).includes("Theorem 3"));
  assert.ok(read("signal/THM3.zh.md").includes("Plancherel"));
  assert.equal(book.points,0);
  {
    const x={task:book.task,role:"challenger",case:"B09",shape:[31,1,123,1]};
    const blocked={...book,library_only:[],records:[],floors:{...book.floors,B09:999999}};
    assert.ok(ctx.spCheck(x,blocked,true).value>0);
    blocked.library_only.push(x.shape);
    assert.throws(()=>ctx.spCheck(x,blocked,true),/threshold/);
    assert.throws(()=>ctx.spCheck({...x,shape:[31,12,27,1]},blocked,true),/threshold/);
  }
  assert.equal(book.records.length,desk.entries);
  assert.deepEqual(Object.keys(book.roles),["challenger"]);
  assert.equal("pending" in book||"pending" in desk,false);
  assert.equal(desk.tracks,new Set(book.records.map(r=>r.case)).size);
  assert.equal(desk.cases,Object.keys(book.limits).length);
  assert.equal(desk.contributors,new Set(book.records.map(r=>r.owner_id)).size);
  for(const file of [task.page.endsWith("/")?task.page+"index.html":task.page,task.join,task.protocol,...Object.values(book.roles)])
    assert.doesNotMatch(read(file),/defend|defense|答辩/i);
  const x=book.demo.candidate;
  const {candidate,stress,...control}=book.demo;
  assert.deepEqual(js(ctx.spCheck(x,book)),control);
  assert.deepEqual(book.layers,["Assumption Audit","Proof Audit","Counterexample Search"]);
  assert.deepEqual(js(ctx.spReplay(x).probes),stress.probes);
  assert.deepEqual(js(ctx.spReplay(x).checks),stress.checks);
  assert.equal(control.first,31);
  assert.equal(control.value,309269);
  assert.deepEqual(book.certificate.shape,x.shape);
  for(const id of ["assumptions","proof","counterexamples"])
    assert.ok(read("signal/index.html").includes('id="'+id+'"'));
  const digest="da554088954a64cae64c";
  assert.equal((await ctx.checkCandidate(JSON.stringify(x),load)).digest,digest);
  await assert.rejects(ctx.checkCandidate(JSON.stringify(x),load,true),/threshold/);
  for(const [id,k] of Object.entries(book.radii)){
    const trial={...x,case:id,shape:[k+1,1,25,1]};
    assert.ok(ctx.spCheck(trial,{...book,records:[]},true).value>book.floors[id]);
  }
  for(const n of [1,2,3,4,5,6,7,8]){
    const item={id:4,user:{login:"test"},updated_at:"2026-02-01T00:00:00Z",
      issue_url:"https://api.github.com/repos/"+book.repo+"/issues/3",
      body:"SNRQ1 | "+task.task+" | residual "+n+" | 0/12 | running"};
    if(n>4){assert.equal(parseSession(item,book.repo,3),null);continue}
    assert.equal(parseSession(item,book.repo,3).seed,"C"+["04","06","08","09"][(n-1)%4]);
  }
  const local={...book,records:[{...book.demo,issue:71,digest,case:x.case,role:x.role}]};
  const mock=path=>path===task.board?local:load(path);
  const y={task:x.task,role:"defender",case:x.case,issue:71,digest,checks:stress.checks,probes:stress.probes};
  await assert.rejects(ctx.checkCandidate(JSON.stringify(y),mock,true));
  await assert.rejects(ctx.checkCandidate(JSON.stringify({...x,role:"defender"}),mock));
  for(const bad of [{...x,shape:[30,1,125,1]},{...x,shape:[]},{...x,case:"toString"},{...x,case:"B04"},
                    {...y,probes:[0]},{...y,checks:[1,2,3]},{...y,issue:95},{...y,id:1}]){
    await assert.rejects(ctx.checkCandidate(JSON.stringify(bad),mock,true));
  }
  const replay={...book,records:[]};
  for(const r of book.records){
    const result=js(ctx.spCheck(r.candidate,replay,true));
    for(const [k,v] of Object.entries(result))assert.deepEqual(r[k],v);
    assert.equal(receipts[r.issue].status,"verified");
    assert.equal(receipts[r.issue].digest,r.digest);
    assert.ok(account.results.some(a=>a.issue===r.issue&&a.owner_id===r.owner_id));
    const proof=await ctx.checkCandidate(JSON.stringify(r.candidate),load);
    assert.equal(proof.digest,r.digest);
    assert.equal(proof.value,r.value);
    assert.equal(r.role,"challenger");
    replay.records.push(r);
  }
  console.log("C-SP-001-Error-Sensing-Collision exact finite collision, dual bounds, records, challenge validation and navigation passed.");
})().catch(e=>{console.error(e);process.exitCode=1});

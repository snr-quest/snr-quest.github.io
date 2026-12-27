"use strict";
const fs=require("node:fs"),vm=require("node:vm"),assert=require("node:assert/strict");
const {webcrypto}=require("node:crypto");
const {parseSession}=require("./sessions.js");
const read=f=>fs.readFileSync("_site/"+f,"utf8"),load=f=>JSON.parse(read(f));
const catalog=load("problems.json"),task=catalog.signal_processing.find(a=>a.id==="C-SP-002-Window-Energy-Recovery");
const book=load(task.board),desk=load("desk.json").energy;
const account=load("accounts.json"),receipts=load("receipts.json");
const ctx=vm.createContext({crypto:webcrypto,TextEncoder});
vm.runInContext(["energy-check","account-check"].map(f=>fs.readFileSync(f+".js","utf8")).join("\n"),ctx);
const js=x=>JSON.parse(JSON.stringify(x));
(async()=>{

  assert.equal(book.task,"window-energy-v1");
  assert.equal(task.task,book.task);
  assert.equal(book.points,0);
  {
    const x={task:book.task,role:"challenger",case:"E99R",shape:[29000,390,1375]};
    const blocked={...book,library_only:[],records:[],floors:{...book.floors,E99R:999999}};
    assert.ok(ctx.energyCheck(x,blocked,true).value>0);
    blocked.library_only.push(x.shape);
    assert.throws(()=>ctx.energyCheck(x,blocked,true),/threshold/);
    assert.throws(()=>ctx.energyCheck({...x,shape:[18000,390,3000]},blocked,true),/threshold/);
  }
  assert.equal(book.records.length,desk.entries);
  assert.deepEqual(Object.keys(book.roles),["challenger"]);
  assert.equal("pending" in book||"pending" in desk,false);
  assert.equal(desk.tracks,new Set(book.records.map(r=>r.case)).size);
  assert.equal(desk.cases,Object.keys(book.limits).length);
  assert.equal(desk.contributors,new Set(book.records.map(r=>r.owner_id)).size);
  for(const file of [task.page.endsWith("/")?task.page+"index.html":task.page,task.join,task.protocol,...Object.values(book.roles)])
    assert.doesNotMatch(read(file),/defend|defense|答辩/i);
  assert.equal(book.envelope_ppm.length,231);
  assert.ok(read(task.protocol).includes("Theorem 3"));
  for(const f of ["index.html","signal/index.html","desk/index.html"])
    assert.ok(read(f).includes("energy.html"));
  for(const [role,f] of Object.entries({auto:book.join,...book.roles}))
    assert.ok(read(f).includes("--role "+role)&&read(f).includes(book.revision));
  assert.equal(book.cases.length,6);
  const ids=["E90Q","E95Q","E99Q","E90R","E95R","E99R"];
  for(const {candidate:x,stress,...control} of book.cases){
    assert.deepEqual(js(ctx.energyCheck(x,book)),control);
    assert.deepEqual(js(ctx.energyReplay(x)),stress);
    assert.equal(control.value,book.floors[x.case]);
    if(x.case.endsWith("R")){
      const witness=book.witnesses[x.shape.join()];
      assert.ok(witness.max_difference<1e-10&&witness.min_share>=control.energy/1e6);
    }
    assert.ok(read(book.prompts[x.case]).includes("--role auto --case "+x.case));
    await assert.rejects(ctx.checkCandidate(JSON.stringify(x),load,true),/threshold/);
  }
  for(let n=1;n<=12;n++){
    const item={id:4,user:{login:"test"},updated_at:"2026-02-01T00:00:00Z",
      issue_url:"https://api.github.com/repos/"+book.repo+"/issues/3",
      body:"SNRQ1 | "+task.task+" | energy "+n+" | 0/3 | running"};
    if(n>6){assert.equal(parseSession(item,book.repo,3),null);continue}
    assert.equal(parseSession(item,book.repo,3).seed,"C"+ids[(n-1)%6].slice(1));
  }
  const x=book.demo.candidate,{digest}=await ctx.checkCandidate(JSON.stringify(x),load);
  const local={...book,records:[{...book.demo,issue:71,digest,case:x.case,role:x.role}]};
  const mock=path=>path===task.board?local:load(path);
  const y={task:x.task,role:"defender",case:x.case,issue:71,digest,checks:book.demo.stress.checks};
  await assert.rejects(ctx.checkCandidate(JSON.stringify(y),mock,true));
  await assert.rejects(ctx.checkCandidate(JSON.stringify({...x,role:"defender"}),mock));
  assert.ok((await ctx.checkCandidate(JSON.stringify({...x,shape:[27325,364,0]}),mock,true)).value>330887);
  for(const bad of [{...x,shape:[21100,240,0]},{...x,shape:[]},{...x,case:"toString"},{...x,case:"E99R"},
                    {...y,digest:"0".repeat(20)},{...y,checks:[1,2,3]},{...y,issue:95},{...y,id:1}]){
    await assert.rejects(ctx.checkCandidate(JSON.stringify(bad),mock,true));
  }
  const replay={...book,records:[]};
  for(const r of book.records){
    const result=js(ctx.energyCheck(r.candidate,replay,true));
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
  console.log("C-SP-002-Window-Energy-Recovery window concentration, probability and raw pairs, records, challenge validation and navigation passed.");
})().catch(e=>{console.error(e);process.exitCode=1});

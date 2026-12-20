"use strict";
const fs=require("node:fs"),vm=require("node:vm"),assert=require("node:assert/strict");
const {webcrypto}=require("node:crypto");
const {parseSession}=require("./sessions.js");
const read=f=>fs.readFileSync("_site/"+f,"utf8"),load=f=>JSON.parse(read(f));
const catalog=load("problems.json"),task=catalog.signal_processing.find(a=>a.id==="SP-001");
const book=load(task.board),desk=load("desk.json").signal;
const account=load("accounts.json"),receipts=load("receipts.json");
const ctx=vm.createContext({crypto:webcrypto,TextEncoder});
vm.runInContext(["sensing-check","account-check"].map(f=>fs.readFileSync(f+".js","utf8")).join("\n"),ctx);
const js=x=>JSON.parse(JSON.stringify(x));
(async()=>{

  assert.equal(book.task,"error-sensing-v1");
  assert.equal(task.task,book.task);
  for(const f of ["index.html","signal/index.html","audits/index.html","formal/index.html","account/index.html","desk/index.html"])
    assert.ok(read(f).includes('signal/index.html'));
  for(const [role,f] of Object.entries({auto:book.join,...book.roles})){
    assert.ok(read(f).includes("--role "+role)&&read(f).includes(book.revision));
  }
  assert.ok(read(task.protocol).includes("Theorem 3"));
  assert.equal(book.points,0);
  assert.equal(book.records.length,desk.entries);
  assert.equal(book.pending.length,desk.pending);
  const x=book.demo.candidate;
  const {candidate,stress,...control}=book.demo;
  assert.deepEqual(js(ctx.spCheck(x,book)),control);
  assert.deepEqual(js(ctx.spSignals(x).splits),stress.splits);
  assert.deepEqual(js(ctx.spCodes([-.059,.059,-.001,.001],4,60000)),[0,15,7,8]);
  for(const v of [0,1e-11,.0075,-.0075,.06,-.061])assert.equal(ctx.spCodes([v],4,60000),null);
  const digest="45f2af00110e49a0fb1f";
  assert.equal((await ctx.checkCandidate(JSON.stringify(x),load)).digest,digest);
  await assert.rejects(ctx.checkCandidate(JSON.stringify(x),load,true),/threshold/);
  for(const [id,p] of Object.entries({B04:299,B06:299,B08:109,B09:106})){
    const trial={...x,case:id,tones:[1000,p,100]};
    assert.ok(ctx.spCheck(trial,{...book,records:[]},true).value>book.floors[id]);
  }
  for(const n of [1,2,3,4,5,6,7,8]){
    const item={id:4,user:{login:"test"},updated_at:"2026-02-01T00:00:00Z",
      issue_url:"https://api.github.com/repos/"+book.repo+"/issues/3",
      body:"SNRQ1 | "+task.task+" | residual "+n+" | 0/12 | running"};
    assert.equal(parseSession(item,book.repo,3).seed,(n<5?"C":"D")+["04","06","08","09"][(n-1)%4]);
  }
  const local={...book,records:[{...book.demo,issue:71,digest,case:x.case,role:x.role}],pending:[71]};
  const mock=path=>path===task.board?local:load(path);
  const y={task:x.task,role:"defender",case:x.case,issue:71,digest,codes:control.codes,splits:stress.splits};
  assert.equal((await ctx.checkCandidate(JSON.stringify(y),mock,true)).value,40);
  for(const bad of [{...x,tones:[800,0,100]},{...x,tones:[]},{...x,case:"toString"},{...x,case:"B09"},
                    {...y,splits:Array(12).fill(0)},{...y,codes:[1,2,3]},{...y,issue:95},{...y,id:1}]){
    await assert.rejects(ctx.checkCandidate(JSON.stringify(bad),mock,true));
  }
  local.pending=[];
  await assert.rejects(ctx.checkCandidate(JSON.stringify(y),mock,true),/duplicate/);
  const replay={...book,records:[],pending:[]};
  for(const r of book.records){
    const result=js(ctx.spCheck(r.candidate,replay,true));
    for(const [k,v] of Object.entries(result))assert.deepEqual(r[k],v);
    assert.equal(receipts[r.issue].status,"verified");
    assert.equal(receipts[r.issue].digest,r.digest);
    assert.ok(account.results.some(a=>a.issue===r.issue&&a.owner_id===r.owner_id));
    const proof=await ctx.checkCandidate(JSON.stringify(r.candidate),load);
    assert.equal(proof.digest,r.digest);
    assert.equal(proof.value,r.value);
    if(r.role==="challenger")replay.pending.push(r.issue);
    else{
      const p=replay.records.find(a=>a.issue===r.candidate.issue);
      assert.notEqual(p.owner_id,r.owner_id);
      replay.pending.splice(replay.pending.indexOf(p.issue),1);
    }
    replay.records.push(r);
  }
  assert.deepEqual(replay.pending,book.pending);
  console.log("SP-001 samples, range sweep, records, independent replies and navigation passed.");
})().catch(e=>{console.error(e);process.exitCode=1});

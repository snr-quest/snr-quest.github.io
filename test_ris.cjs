"use strict";
const fs=require("node:fs"),vm=require("node:vm"),assert=require("node:assert/strict");
const {webcrypto,createHash}=require("node:crypto");
const {parseSession}=require("./sessions.js");
const read=f=>fs.readFileSync("_site/"+f,"utf8"),load=f=>JSON.parse(read(f));
const task=load("problems.json").audits.find(a=>a.task==="ris-300-v1");
const book=load(task.board),data=load(book.data),desk=load("desk.json").ris;
const account=load("accounts.json"),receipts=load("receipts.json");
const ctx=vm.createContext({crypto:webcrypto,TextEncoder});
vm.runInContext(["ris-check","account-check"].map(f=>fs.readFileSync(f+".js","utf8")).join("\n"),ctx);
const js=x=>JSON.parse(JSON.stringify(x));
(async()=>{
  assert.equal(createHash("sha256").update(read(book.data)).digest("hex"),book.sha256);
  assert.ok(read(task.page).includes("C-MA-007-RIS-Mirror-Beam")&&read("index.html").includes(task.page));
  assert.ok(read("audits/index.html").includes("ris.html")&&read(task.join).includes("--role auto"));
  for(const role of ["challenger"])assert.ok(read(task.roles[role]).includes("--role "+role));
  assert.equal(book.points,0);
  assert.equal(book.records.length,desk.entries);
  assert.deepEqual(Object.keys(book.roles),["challenger"]);
  assert.equal("pending" in book||"pending" in desk,false);
  assert.equal(desk.tracks,new Set(book.records.map(r=>r.case)).size);
  assert.equal(desk.cases,Object.keys(book.limits).length);
  assert.equal(desk.contributors,new Set(book.records.map(r=>r.owner_id)).size);
  for(const file of [task.page.endsWith("/")?task.page+"index.html":task.page,task.join,task.protocol,...Object.values(book.roles)])
    assert.doesNotMatch(read(file),/defend|defense|答辩/i);
  const demo=book.demo;
  assert.deepEqual(js(ctx.risBand(demo.candidate,data)),{sim:demo.sim,meas:demo.meas,count:5,value:177});
  assert.deepEqual(js(ctx.risStress(demo.candidate,data)),demo.stress);
  await assert.rejects(ctx.checkCandidate(JSON.stringify(demo.candidate),load,true),/threshold/);
  for(let n=1;n<=8;n++){
    const item={id:4,user:{login:"test"},updated_at:"2026-02-01T00:00:00Z",
      issue_url:"https://api.github.com/repos/"+book.repo+"/issues/3",
      body:"SNRQ1 | "+task.task+" | mirror "+n+" | 0/21 | running"};
    if(n>4){assert.equal(parseSession(item,book.repo,3),null);continue}
    assert.equal(parseSession(item,book.repo,3).seed,"C"+["08","10","12","15"][(n-1)%4]);
  }
  assert.equal(book.frozen,true);
  assert.deepEqual(book.available,[]);
  const counts=Object.values(book.frontier).map(rows=>rows.length);
  assert.deepEqual(counts,[2,3,4,6]);
  for(const rows of Object.values(book.frontier)){
    for(const item of rows){
      const band=js(ctx.risBand(item.candidate,data));
      assert.equal(band.count,item.count);
      assert.equal(band.value,item.value);
      assert.deepEqual(js(ctx.risStress(item.candidate,data)),item.stress);
    }
  }
  const x={...demo.candidate,case:"T12",left:-360,right:-241,start:302,end:320};
  const local={...book,frozen:false,records:[]};
  const mock=path=>path===task.board?local:load(path);
  await assert.rejects(ctx.checkCandidate(JSON.stringify(x),load,true),/threshold/);
  const challenge=await ctx.checkCandidate(JSON.stringify(x),mock,true);
  assert.equal(challenge.digest,"89e314cea5ea49a99045");
  assert.equal(challenge.value,893);
  local.records.push({issue:502,digest:challenge.digest,candidate:x,case:x.case,role:x.role,count:10,value:893});
  await assert.rejects(ctx.checkCandidate(JSON.stringify(x),mock,true),/threshold/);
  const stress=ctx.risStress(x,data);
  const y={task:x.task,role:"defender",case:x.case,issue:502,digest:challenge.digest,
           shift:stress.shift,corrected:stress.corrected};
  await assert.rejects(ctx.checkCandidate(JSON.stringify(y),mock,true));
  await assert.rejects(ctx.checkCandidate(JSON.stringify({...x,role:"defender"}),mock));
  assert.equal(stress.rescued,2);
  for(const bad of [{...x,case:"toString"},{...x,left:-999},{...x,end:304},
                    {...y,shift:0},{...y,digest:"0".repeat(20)},{...y,corrected:[]},{...y,owner_id:8}]){
    await assert.rejects(ctx.checkCandidate(JSON.stringify(bad),mock,true));
  }
  const replay={...book,frozen:false,records:[]};
  for(const r of book.records){
    const result=js(ctx.risCheck(r.candidate,replay,data,true));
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
  console.log("C-MA-007-RIS-Mirror-Beam checked simulation, measured S21, challenge validation, accounts and activity.");
})().catch(err=>{console.error(err);process.exitCode=1});

"use strict";
const fs=require("node:fs"),vm=require("node:vm"),assert=require("node:assert/strict");
const {webcrypto,createHash}=require("node:crypto");
const {parseSession}=require("./sessions.js");
const read=f=>fs.readFileSync("_site/"+f,"utf8"),load=f=>JSON.parse(read(f));
const catalog=load("problems.json"),task=catalog.audits.find(a=>a.task==="airy-128-v1");
const book=load(task.board),data=load(book.data),desk=load("desk.json").airy;
const account=load("accounts.json"),receipts=load("receipts.json");
const ctx=vm.createContext({crypto:webcrypto,TextEncoder});
vm.runInContext(["airy-check","account-check"].map(f=>fs.readFileSync(f+".js","utf8")).join("\n"),ctx);
const js=x=>JSON.parse(JSON.stringify(x));
(async()=>{
  const all=["practice.html","index.html","crb.html","assumptions.html","senf.html","ris.html","airy.html"];
  for(const f of all){
    const html=read("audits/"+f);
    const [tabs]=html.match(/<div class="labTabs"[^>]*>.*?<\/div>/g)||[];
    assert.ok(tabs&&html.includes(".labTabs a[aria-current]"));
    assert.deepEqual(Array.from(tabs.matchAll(/<a href="([^"]+)"/g),m=>m[1]),all);
    assert.equal((tabs.match(/aria-current="page"/g)||[]).length,1);
    assert.ok(tabs.includes('href="'+f+'" aria-current="page"'));
  }
  assert.ok(read("index.html").includes(task.page)&&read(task.join).includes("--role auto"));
  for(const r of ["challenger"])assert.ok(read(book.roles[r]).includes("--role "+r));
  assert.equal(createHash("sha256").update(read(book.data)).digest("hex"),book.sha256);
  assert.equal(book.points,0);
  assert.equal(data.rows.length,91);
  assert.equal(book.records.length,desk.entries);
  assert.deepEqual(Object.keys(book.roles),["challenger"]);
  assert.equal("pending" in book||"pending" in desk,false);
  assert.equal(desk.tracks,new Set(book.records.map(r=>r.case)).size);
  assert.equal(desk.cases,Object.keys(book.limits).length);
  assert.equal(desk.contributors,new Set(book.records.map(r=>r.owner_id)).size);
  for(const file of [task.page.endsWith("/")?task.page+"index.html":task.page,task.join,task.protocol,...Object.values(book.roles)])
    assert.doesNotMatch(read(file),/defend|defense|答辩/i);
  const x=book.demo.candidate;
  assert.equal(book.default_case,"R80");
  assert.deepEqual(book.offset_mm,[-40,-20,0,20,40]);
  for(const [key,control] of Object.entries(book.controls)){
    const values=ctx.airyCoverage(x.amps,data,key);
    assert.deepEqual(js(ctx.airyBest(values,book.limits[key],data)),control);
    if(control.count<5)assert.throws(()=>ctx.airyCheck({...x,case:key},book,data),/threshold/);
    else assert.deepEqual(js(ctx.airyCheck({...x,case:key},book,data)),control);
  }
  assert.deepEqual(Object.values(book.controls).map(r=>r.count),[79,69,53,23,70,60,24,0]);
  for(const [key,benchmark] of Object.entries(book.benchmarks)){
    let best={...book.controls[key],issue:null,amps:x.amps};
    for(const [issue,old] of Object.entries(book.archive)){
      const values=ctx.airyCoverage(old.amps,data,key);
      const r=js(ctx.airyBest(values,book.limits[key],data));
      if(ctx.airyBetter(r,best))best={...r,issue:+issue,amps:old.amps};
      assert.throws(()=>ctx.airyCheck({...old,case:key},book,data,true),/threshold/);
    }
    assert.deepEqual(best,benchmark);
  }
  // An independent one-coordinate search must pass the same account gate.
  const candidate={...x,case:"R80"};
  let found=false;
  for(let i=0;i<8&&!found;i++)for(let w=1;w<=16&&!found;w++){
    candidate.amps=[...book.benchmarks.R80.amps];candidate.amps[i]=w;
    const trial=ctx.airySearchScore(candidate.amps,data,candidate.case);
    if(trial.count>=5&&ctx.airyBetter(trial,book.benchmarks.R80)&&candidate.amps.reduce(ctx.airyGcd)===1){
      const offline={...book,records:[]};
      const result=await ctx.checkCandidate(JSON.stringify(candidate),p=>p===task.board?offline:load(p),true);
      assert.equal(result.value,trial.value);
      offline.records.push({...trial,candidate,case:"R80",role:"challenger"});
      assert.throws(()=>ctx.airyCheck(candidate,offline,data,true),/threshold/);
      found=true;
    }
  }
  assert.ok(found);
  const crossed=[...Array(2)].map((_,i)=>[...Array(10)].map((_,j)=>i===Math.floor(j/5)?800000:0));
  assert.equal(ctx.airyBest(ctx.airyEnvelope(crossed),800000,data).count,0);
  assert.deepEqual(js(ctx.airyStress(x,data)),book.demo.stress);
  assert.equal(book.demo.count,53);
  assert.equal(book.demo.stress.count,24);
  assert.equal((await ctx.checkCandidate(JSON.stringify(x),load)).digest,"2ef95ebf0aaf92b6bcef");
  await assert.rejects(ctx.checkCandidate(JSON.stringify(x),load,true),/threshold/);
  for(const n of [1,2,3,4,5,6,7,8,9]){
    const item={id:4,user:{login:"test"},updated_at:"2026-02-01T00:00:00Z",
      issue_url:"https://api.github.com/repos/"+book.repo+"/issues/3",
      body:"SNRQ1 | "+task.task+" | shadow "+n+" | 0/5 | running"};
    if(n>8){assert.equal(parseSession(item,book.repo,3),null);continue}
    assert.equal(parseSession(item,book.repo,3).seed,(n>4?"R":"C")+["70","75","80","83"][(n-1)%4]);
  }
  const local={...book,records:[{...book.demo,issue:71,digest:"2ef95ebf0aaf92b6bcef",case:x.case,role:x.role}]};
  const mock=path=>path===task.board?local:load(path);
  const y={task:x.task,role:"defender",case:x.case,issue:71,digest:local.records[0].digest,shift:40,corrected:book.demo.stress.corrected};
  await assert.rejects(ctx.checkCandidate(JSON.stringify(y),mock,true));
  await assert.rejects(ctx.checkCandidate(JSON.stringify({...x,role:"defender"}),mock));
  for(const bad of [{...x,amps:[2,2,2,2,2,2,2,2]},{...x,amps:[]},{...x,case:"toString"},
                    {...y,shift:0},{...y,corrected:[1,2,3,4,5]},{...y,issue:95},{...y,id:1}]){
    await assert.rejects(ctx.checkCandidate(JSON.stringify(bad),mock,true));
  }
  const replay={...book,records:[]};
  for(const r of book.records){
    const result=js(ctx.airyCheck(r.candidate,replay,data,true));
    for(const [k,v] of Object.entries(result))assert.deepEqual(r[k],v);
    const cmp=book.comparisons[r.issue],amps=r.candidate.amps,t=book.limits[r.case];
    const masks=ctx.airyMasks(amps,data),run=js(ctx.airyBest(ctx.airyEnvelope(masks),t,data));
    assert.deepEqual(run,cmp.common);
    assert.deepEqual(js(ctx.airyBest(masks[2],t,data)),cmp.nominal);
    assert.deepEqual(js(masks.map(m=>run.count?Math.min(...m.slice(run.first,run.last+1)):null)),cmp.per_offset_min);
    assert.equal(receipts[r.issue].status,"verified");
    assert.equal(receipts[r.issue].digest,r.digest);
    assert.ok(account.results.some(a=>a.issue===r.issue&&a.owner_id===r.owner_id));
    const proof=await ctx.checkCandidate(JSON.stringify(r.candidate),load);
    assert.equal(proof.digest,r.digest);
    assert.equal(proof.value,r.value);
    assert.equal(r.role,"challenger");
    replay.records.push(r);
  }
  console.log("C-MA-008-Occluded-Robust-Focusing controls, energy, shifts, challenge validation and shared audit navigation passed.");
})().catch(e=>{console.error(e);process.exitCode=1});

"use strict";
const assert=require("node:assert/strict");
const {webcrypto}=require("node:crypto");
const fs=require("node:fs");
const vm=require("node:vm");
const sources=["metrics","checks","branch-check","hunt-check","crb-check","assumption-check","design-check","ris-check","airy-check","sensing-check","energy-check","account-check"];
const context=vm.createContext({crypto:webcrypto,URL,TextEncoder});
vm.runInContext(sources.map(file=>fs.readFileSync(file+".js","utf8")).join("\n"),context);
const {deviceKey,matchesDevice,fresh,newIssue,accountPayload,checkCandidate}=context;
const repo="snr-quest/snr-quest.github.io";
const load=path=>JSON.parse(fs.readFileSync("_site/"+path,"utf8"));

// The profile is a view. Keep the full book available for reviews and scoring.
{
  const book={
    proofs:[5,19,11,13,17,3,1].map(issue=>({issue,owner_id:7,task:"es-v1",id:"ES"+issue})),
    transfers:[{owner_id:7,task:"library",issue:18,id:"LR01"}],
    tree_proofs:[{owner_id:7,task:"tree-v1",issue:null,pr:21,id:"CD-005",package:"cd005",package_path:"formal/proofs/cd005"}],
    results:[
      {owner_id:7,task:"nf-design-v2",issue:16,candidate:{case:"A32"}},
      {owner_id:7,task:"nf-design-v2",issue:15,candidate:{case:"A32"}},
      {owner_id:7,task:"nf-design-v2",issue:14,candidate:{case:"A64"}},
      {owner_id:7,task:"sim-rs-v1",issue:10,candidate:{layer:3}},
      {owner_id:7,task:"sim-rs-v1",issue:12,candidate:{layer:6}},
      {owner_id:7,task:"pilot64-v1",issue:6,candidate:{}},
      {owner_id:7,task:"pilot64-v1",issue:20,candidate:{},verifications:[{owner_id:8,issue:24}]},
      {owner_id:8,task:"nf-design-v2",issue:22,candidate:{case:"A32"}},
      {owner_id:8,task:"nf-design-v2",issue:23,candidate:{case:"A64"},status:"invalid"}
    ]
  };
  const before=JSON.stringify(book);
  const recent=context.recentCompletions(book);
  assert.deepEqual(Array.from(recent.get(7),x=>x.record.issue??x.record.pr),[21,20,19,18,17,16,14,13,12,11]);
  assert.deepEqual(Array.from(recent.get(8),x=>x.record.issue),[22]);
  assert.equal(context.recentCompletions({results:[]}).size,0);
  assert.equal(JSON.stringify(book),before);
  const live=load("accounts.json");
  const app=JSON.parse(fs.readFileSync("_site/account/index.html","utf8").match(/<script>const DATA=(.*?);<\/script>/)[1]);
  for(const type of ["proofs","transfers","results"])assert.deepEqual(app[type],live[type]);
  for(const [id,info] of Object.entries(app.proofLabels)){
    assert.equal(info.title.length,2);
    assert.deepEqual(info.title,load("formal/tasks/"+id+".json").title);
    assert.ok(fs.existsSync("_site/formal/"+info.page));
  }
  const orderOf=r=>Number.isInteger(r.issue)?r.issue:Number.isInteger(r.pr)?r.pr:0;
  for(const rows of context.recentCompletions(live).values()){
    assert.ok(rows.length<=10);
    assert.ok(rows.every((x,i)=>!i||orderOf(x.record)<=orderOf(rows[i-1].record)));
  }
}

(async()=>{
  const now=Date.now();
  const device={secret:"a".repeat(64),uid:7,login:"alice",started:now};
  assert.ok(fresh(device,now));
  assert.ok(!fresh(device,now+1200000));
  assert.ok(fresh({...device,issue:8},now+1200000));
  assert.ok(!fresh({...device,issue:8},now+30*86400000));
  const key=await deviceKey(device,repo);
  assert.notEqual(key,await deviceKey({...device,uid:12},repo));
  assert.notEqual(key,await deviceKey({...device,secret:"b".repeat(64)},repo));
  const data=accountPayload("device",{key});
  assert.ok(!newIssue(repo,data).url.includes(device.secret));
  const issue={...data,number:8,state:"open",user:{id:7,type:"User",login:"alice"},
               url:"https://api.github.com/repos/"+repo+"/issues/8"};
  assert.ok(matchesDevice(issue,device,key,repo));
  assert.ok(!matchesDevice(issue,{...device,issue:5},key,repo));
  const pending={...device,uid:null,keyLogin:"alice"};
  const fingerprint=await deviceKey(pending,repo);
  const snapshot={repo,devices:[{issue:8,owner_id:7,key:fingerprint}],users:[{id:7,user:"Alice"}]};
  const confirmed={...pending,uid:7,issue:8};
  assert.ok(fresh(pending,now)&&fresh(confirmed,now));
  assert.equal(fingerprint,await deviceKey(confirmed,repo));
  assert.equal(context.publishedDevice(snapshot,pending,fingerprint,repo).user.id,7);
  assert.equal(context.publishedDevice(snapshot,confirmed,fingerprint,repo).number,8);
  for(const invalid of [{repo:"other"},{devices:[]},{users:[{id:7,user:"Bob"}]}]){
    assert.equal(context.publishedDevice({...snapshot,...invalid},pending,fingerprint,repo),null);
  }
  assert.equal(context.publishedDevice(snapshot,confirmed,key,repo),null);
  assert.equal(context.publishedDevice(snapshot,{...confirmed,uid:3},fingerprint,repo),null);
  for(const change of [{state:"closed"},{pull_request:{}},{user:{...issue.user,id:12}},
                       {user:{...issue.user,type:"Bot"}},{title:"bad"},{body:"{}"},{url:"other"}]){
    assert.ok(!matchesDevice({...issue,...change},device,key,repo));
  }
  const manual=newIssue(repo,{title:"test",body:"x".repeat(7000)});
  assert.ok(manual.manual&&!new URL(manual.url).searchParams.has("body"));
  const raw=JSON.stringify({task:"pilot64-v1",pilots:[-17,-14,-5,-2,2,16,23,26]});
  const ofdm=await checkCandidate(raw,load);
  assert.equal(ofdm.digest,"14888ba578c4167f68b7");
  assert.equal(ofdm.value,5070011377);
  await assert.rejects(checkCandidate(raw.replace("{",'{"owner":1,'),load));
  await assert.rejects(checkCandidate('{"task":"unregistered"}',load));
  for(const row of load("problems.json").problems.filter(r=>r.kind==="research")){
    const obj=JSON.stringify({task:row.task,[row.field]:load(row.board).baseline[row.field]});
    assert.equal((await checkCandidate(obj,load)).value,row.reference);
    await assert.rejects(checkCandidate(obj,load,true),/duplicate/);
  }
  const branches=load("branches.json");
  const word=context.inputs(branches,branches.cases[0]).remaining[0];
  const pack=await checkCandidate(JSON.stringify({task:branches.task,branch:1,kind:"pack",data:[word]}),load);
  assert.equal(pack.value,1);
  assert.ok(pack.title.startsWith("SNR Branch | del16-w68-v1 | "));
  const rs=load("audits/rs.json"),ref=rs.tracks[5].reference;
  const sim=await checkCandidate(JSON.stringify({task:rs.task,layer:7,mask:ref.mask}),load);
  assert.equal(sim.value,ref.ppm);
  assert.ok(sim.title.startsWith("SNR Diffraction | sim-rs-v1 | L7 | "));
  const v2={task:"crb-design-v2",case:"C32",range100:2400,sin10000:7500};
  const loss=await checkCandidate(JSON.stringify(v2),load,false);
  assert.equal(loss.value,120175);
  assert.ok(loss.title.startsWith("SNR Design | crb-design-v2 | C32 | "));
  await assert.rejects(checkCandidate(JSON.stringify({...v2,a:[]}),load,true));
  const cr=load("audits/crb-v1.json").tracks[0],crRaw=JSON.stringify(cr.reference);
  const checkedCrb=await checkCandidate(crRaw,load);
  assert.equal(checkedCrb.value,cr.floor);
  assert.equal(checkedCrb.title,"SNR CRB | crb-array-v1 | 32 | 1ce1f55d837bfc4734d0");
  await assert.rejects(checkCandidate(crRaw,load,true),/threshold/);
  const cases=load("audits/assumptions-v1.json").cases;
  for(const c of cases){
    const pair=JSON.stringify(c.reference);
    const checked=await checkCandidate(pair,load);
    assert.equal(checked.value,c.floor);
    assert.ok(checked.title.startsWith("SNR Assumption | nf-assumptions-v1 | "+c.id+" | "));
    await assert.rejects(checkCandidate(pair,load,true),/threshold/);
  }
  for(const x of load("accounts.json").results){
    // The SENF check needs the NFD file handles provided by test_senf.cjs.
    if(x.task==="senf-lobes-v1")continue;
    const c=await checkCandidate(JSON.stringify(x.candidate),load);
    assert.equal(c.digest,x.digest);
    assert.equal(c.value,x.value);
  }
  console.log("Device binding and independent result checks passed");
})().catch(e=>{console.error(e);process.exitCode=1});

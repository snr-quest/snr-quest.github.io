"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs");
const {execFileSync}=require("node:child_process");
const {simSolve,verifySim,simWaves,simChoice}=require("./audit-check.js");
const {parseSession}=require("./sessions.js");
const repo="snr-quest/snr-quest.github.io";
const event=n=>parseSession({issue_url:"https://api.github.com/repos/"+repo+"/issues/3",
  id:10,user:{login:"sample"},updated_at:"2026-12-19T00:00:00Z",
  body:"SNRQ1 | sim-rs-v1 | audit "+n+" | 1/1 | finished"},repo,3);
assert.equal(event(2).seed,"L2");
assert.equal(event(10).seed,"L10");
assert.equal(event(11),null);
assert.equal(event(1),null);
const site="./_site/audits/";
const report=JSON.parse(fs.readFileSync(site+"sim.json","utf8"));
assert.equal(report.evidence,"synthetic");
assert.equal(report.cases.length,36);
assert.equal(require("./_site/problems.json").audits[1].task,report.task);
const script="import sys,json;sys.path.insert(0,'.');import sim;print(json.dumps({i:sim.expected(i) for i in sim.IDS}))";
const expected=JSON.parse(execFileSync(process.platform==="win32"?"python":"python3",["-I","-c",script]));
assert.equal(Object.keys(expected).length,180);
for(const [j,[id,values]] of Object.entries(expected).entries()){
  const spec=JSON.parse(fs.readFileSync(site+"tasks/"+id+".json","utf8"));
  const row=report.cases[spec.case-1];
  assert.equal(spec.id,id);
  assert.equal(spec.p,row.p);
  assert.deepEqual(row.iq,simWaves(row.p,row.k,30));
  if(spec.iq)assert.deepEqual(spec.iq,row.iq);
  const data=simSolve(id[0],row,report.epsilon);
  assert.deepEqual(data,values,id);
  const check=obj=>verifySim(report.task,id,row,report.epsilon,JSON.stringify(obj));
  const cert={task:report.task,id,data};
  assert.ok(check(cert));
  assert.throws(()=>verifySim(report.task,id,row,report.epsilon,'{"id":"A01",'+JSON.stringify(cert).slice(1)));
  assert.throws(()=>check({...cert,data:[true]}));
  assert.throws(()=>check({...cert,score:3}));
  data[0]++;
  assert.equal(check(cert),false);
}
assert.deepEqual(simChoice([3,0,1,0,2,0,3,0]),[9,555555]);
const rs=JSON.parse(fs.readFileSync(site+"rs.json","utf8"));
const {checkWitness}=require("./hunt-check.js");
assert.equal(rs.tracks.length,9);
for(const row of rs.tracks){
  for(const ref of [row.reference,...row.history]){
    const result=checkWitness(rs,row.layer,ref.mask);
    for(const name of ["ppm","stable","drift_ppm","loss_ppm","loss_db","a","b"])assert.equal(result[name],ref[name]);
    result.powers.flat().forEach((v,i)=>assert.ok(Math.abs(v-ref.powers.flat()[i])<6e-11));
  }
}
assert.throws(()=>checkWitness(rs,7,"3".repeat(49)));
console.log("All practice cases, published reversal records and spacing leases passed.");

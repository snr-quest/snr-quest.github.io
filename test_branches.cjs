"use strict";
const assert=require("node:assert/strict");
const {parseSession,sessionView}=require("./sessions.js");
const {inputs,checkBranch}=require("./branch-check.js");
const repo="snr-quest/snr-quest.github.io";
const c={issue_url:"https://api.github.com/repos/"+repo+"/issues/3",user:{login:"a"},id:2,
  updated_at:"2026-12-18T00:00:00Z",body:"SNRQ1 | del16-v1 | case 1 | 4/64 | running"};
const run=parseSession(c,repo,3);
assert.equal(run.seed,"B0001");
assert.equal(parseSession({...c,body:c.body.replace("case 1","case 1141")},repo,3),null);
const seed=parseSession({...c,id:3,body:c.body.replace("case","seed")},repo,3);
assert.equal(sessionView([run,seed],run.updated,300).count,2);
const spec={task:"del16-w68-v1",branch:1,fixed:[],remaining:[0,1,65535]};
const check=(kind,data)=>checkBranch(spec,JSON.stringify({task:spec.task,branch:1,kind,data})).value;
assert.equal(check("pack",[0,65535]),2);
assert.equal(check("cover",[[0,1],[65535]]),2);
assert.throws(()=>check("pack",[0,1]));
assert.throws(()=>check("pack",[1,1]));
assert.throws(()=>check("cover",[[0,65535],[1]]));
assert.throws(()=>check("cover",[[0,1]]));
assert.throws(()=>check("cover",[[0],[1],[1],[65535]]));
if(process.argv[2]){
  const full=require("./_site/branches.json");
  assert.equal(full.cases.length,1140);
  for(const i of [0,19,499,1139]){
    const s=inputs(full,full.cases[i]);
    assert.equal(s.fixed.length+s.need,227);
    assert.equal(s.remaining.length,full.cases[i].size);
  }
  for(const path of process.argv.slice(3)){
    const raw=require("node:fs").readFileSync(path,"utf8"),obj=JSON.parse(raw);
    const result=checkBranch(inputs(full,full.cases[obj.branch-1]),raw);
    assert.equal(result.value,obj.data.length);
  }
}
console.log("Branch sessions, packings and covers passed");

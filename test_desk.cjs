"use strict";
const assert=require("node:assert/strict");
const {parseSession,sessionView}=require("./sessions.js");
const repo="snr-quest/snr-quest.github.io",task="labs451-v1";
const raw={id:22,user:{login:"Tester"},updated_at:"2026-12-18T00:00:00Z",
  issue_url:"https://api.github.com/repos/"+repo+"/issues/3",
  body:"SNRQ1 | labs451-v1 | seed 42 | 25/100 | running"};
const parse=overrides=>parseSession({...raw,...overrides},repo,3);
const run=parse({}),now=run.updated;
assert.equal(run.user,"tester");
assert.equal(run.done,25);
for(const bad of [{issue_url:"other"},{id:-2},{user:null},{user:{login:"bad handle"}},
  {updated_at:null},{body:raw.body+" extra"},{body:raw.body.replace("25","105")},
  {body:raw.body.replace("42","4294967296")},{body:raw.body.replace("running","finished")}])
  assert.equal(parse(bad),null);
const recent=[run,{...run,id:21},{...run,id:3,updated:now-300},
  {...run,id:30,seed:43},{...run,id:9,state:"released"},
  {...run,id:4,updated:now+31},parse({id:40,body:raw.body.replace("25/100 | running","100/100 | finished")})];
const {view,count,active}=sessionView(recent,now,300);
assert.equal(count,2);
assert.equal(active[task],2);
assert.deepEqual(view.filter(r=>r.online).map(r=>r.id),[30,21]);
assert.equal(view.find(r=>r.id===22).phase,"conflict");
assert.equal(view.find(r=>r.id===3).phase,"expired");
assert.equal(sessionView([run],now+299,300).count,1);
assert.equal(sessionView([run],now+300,300).count,0);
async function checkCopy(){
  const url="https://snr-quest.github.io/labs451-v1/join.txt";
  let copied,preview,selected;
  const clipboard={async writeText(value){copied=value}};
  const box={focus(){},select(){selected=this.value}};
  const elements={joinCopy:{},joinLink:{href:url},joinManual:box,
    joinFeedback:{append(button){preview=button}}};
  const context={navigator:{clipboard},$:id=>elements[id],t:zh=>zh,
    note(){},node(){return {setAttribute(){}}}};
  require("node:vm").runInNewContext(require("node:fs").readFileSync("join.js","utf8").replaceAll("@SNR_REPO@",repo),context);
  assert.equal(await elements.joinCopy.onclick(),true);
  assert.ok(copied.includes(url)&&copied.includes("--track --submit")&&copied.includes("#3")&&copied.includes(repo));
  assert.equal(box.hidden,true);
  preview.onclick();
  assert.equal(box.hidden,false);
  assert.equal(selected,copied);
  clipboard.writeText=async()=>{throw new Error("Clipboard unavailable")};
  selected="";
  assert.equal(await elements.joinCopy.onclick(),false);
  assert.equal(selected,copied);
}
checkCopy().then(()=>console.log("Desk and prompt checks passed")).catch(error=>{
  console.error(error);
  process.exitCode=1;
});

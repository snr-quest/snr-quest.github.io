"use strict";
// Public device link for the UI. GitHub authenticates every write independently.
const deviceStore="snrq-device-v1";
const goodId=n=>Number.isSafeInteger(n)&&n>0;
const validLogin=s=>typeof s==="string"&&/^[a-z0-9](?:[a-z0-9-]{0,37}[a-z0-9])?$/i.test(s)&&!s.includes("--");
const hex=bytes=>Array.from(bytes,b=>b.toString(16).padStart(2,"0")).join("");
async function checksum(text){
  return hex(new Uint8Array(await crypto.subtle.digest("SHA-256",new TextEncoder().encode(text))));
}
function fresh(link,now=Date.now()){
  return link&&validLogin(link.login)&&(goodId(link.uid)||
    (link.uid===null&&!link.issue&&link.keyLogin===link.login.toLowerCase()))&&/^[0-9a-f]{64}$/.test(link.secret)&&
    (!("issue" in link)||goodId(link.issue))&&Number.isSafeInteger(link.started)&&
    link.started<=now&&now-link.started<(link.issue?30*86400:1200)*1000;
}
async function deviceKey(link,repo){
  const subject=link.keyLogin?"login/"+link.keyLogin:link.uid;
  return checksum("SNR Quest device v1/"+repo+"/"+subject+"/"+link.secret);
}
function sameOwner(link,id,login){
  return goodId(id)&&validLogin(login)&&(link.uid===null?
    link.keyLogin===login.toLowerCase():id===link.uid);
}
function publishedDevice(data,link,key,repo){
  if(data.repo!==repo)return null;
  for(const d of data.devices||[]){
    if(!goodId(d.issue)||d.key!==key||(link.issue&&link.issue!==d.issue))continue;
    const owner=data.users.find(u=>u.id===d.owner_id);
    if(owner&&sameOwner(link,owner.id,owner.user)){
      return {number:d.issue,user:{id:owner.id,login:owner.user}};
    }
  }
  return null;
}
function matchesDevice(item,link,key,repo){
  return item?.state==="open"&&!Object.hasOwn(item,"pull_request")&&goodId(item.number)&&
    (!link.issue||item.number===link.issue)&&item.user?.type==="User"&&sameOwner(link,item.user.id,item.user.login)&&
    item.url==="https://api.github.com/repos/"+repo+"/issues/"+item.number&&
    item.title==="SNR Account | device"&&typeof item.body==="string"&&item.body.length<1024&&
    item.body.trim()===JSON.stringify({key});
}
function accountPayload(action,body){
  return {title:"SNR Account | "+action,body:JSON.stringify(body)};
}
function newIssue(repo,data){
  const url=new URL("https://github.com/"+repo+"/issues/new");
  url.searchParams.set("title",data.title);
  url.searchParams.set("body",data.body);
  const manual=url.href.length>6500;
  if(manual)url.searchParams.delete("body");
  return {url:url.href,manual};
}
function metricText(task,value,caseId){
  if(task==="window-energy-v1")return caseId?.endsWith("Q")?"≥ "+(value/1e4).toFixed(4)+"%":"Δ "+(value/1e6).toFixed(6);
  if(task==="error-sensing-v2")return "Δ "+(value/1e6).toFixed(6);
  if(task==="airy-128-v1")return (value/10000).toFixed(4)+"%";
  if(task==="crb-design-v2"||task==="nf-design-v2")return (value/10000).toFixed(4)+"%";
  if(task==="senf-lobes-v1"||task==="ris-300-v1")return (value/1000).toFixed(3)+" dB";
  return task==="pilot64-v1"?"μ = "+(value/1e10).toFixed(10):String(value)+(task==="sim-rs-v1"||task==="crb-array-v1"||task==="nf-assumptions-v1"?" ppm":"");
}
// The three verified collections have different internal orders. Issue numbers
// share a single timeline across the repository, including archived tracks.
function recentCompletions(book){
  const orderOf=r=>Number.isInteger(r.issue)?r.issue:Number.isInteger(r.pr)?r.pr:0;
  const byOwner=new Map();
  for(const kind of ["results","proofs","transfers","tree_proofs"]){
    for(const record of book[kind]||[]){
      if(record.status&&record.status!=="verified")continue;
      const {owner_id,task,candidate:c,id}=record;
      const part=kind!=="results"?id:c?.case??(
        c?.branch!=null?"B"+c.branch:
        c?.layer!=null?"L"+c.layer:
        c?.distance!=null?"d="+c.distance:"");
      const key=JSON.stringify([kind,task,part]);
      if(!byOwner.has(owner_id))byOwner.set(owner_id,new Map());
      const tasks=byOwner.get(owner_id);
      if(!tasks.has(key)||orderOf(tasks.get(key).record)<orderOf(record))
        tasks.set(key,{kind,record,part});
    }
  }
  const recent=new Map();
  for(const [owner,tasks] of byOwner){
    const ordered=[...tasks.values()].sort((a,b)=>(orderOf(b.record)-orderOf(a.record))||String(a.record.id??"").localeCompare(String(b.record.id??"")));
    recent.set(owner,ordered.slice(0,10));
  }
  return recent;
}
async function checkCandidate(raw,load,eligible=false){
  const size=new TextEncoder().encode(raw).length;
  if(size>32768)throw Error("size");
  const obj=JSON.parse(raw), task=obj?.task;
  const fieldByTask={"array27-v1":"marks","labs451-v1":"sequence","del16-v1":"words"};
  let prefix="SNR Quest | "+task, value, values;
  if(task!=="del16-w68-v1"&&size>4096)throw Error("size");
  if(task==="pilot64-v1"){
    values=validateFile(raw);
    if(!values)throw Error("format");
    value=Math.round(evaluatePilots(values).worst*1e10);
    if(eligible&&value>5411472162)throw Error("threshold");
  }else if(typeof task==="string"&&Object.hasOwn(fieldByTask,task)){
    const k=fieldByTask[task];
    values=parseResearch(raw,task,k);
    if(!values)throw Error("format");
    const score=scoreResearch[k](values);
    if(!score.valid)throw Error("infeasible");
    value=score.value;
  }else if(task==="del16-w68-v1"&&goodId(obj.branch)){
    const data=await load("branches.json"),row=data.cases[obj.branch-1];
    if(!row)throw Error("scope");
    value=checkBranch(inputs(data,row),raw).value;
    if(eligible&&(row.state!=="open"||(obj.kind==="pack"?value<=row.low:value>=row.high)))throw Error("threshold");
    prefix="SNR Branch | "+task;
  }else if(task==="window-energy-v1"&&size<=1024&&(raw.match(/:/g)||[]).length===4){
    value=energyCheck(obj,await load("signal/sp-002.json"),eligible).value;
    prefix="SNR Window | "+task+" | "+obj.case;
  }else if(task==="error-sensing-v2"&&size<=1024&&(raw.match(/:/g)||[]).length===4){
    const book=await load("signal/sp-001.json");
    value=spCheck(obj,book,eligible).value;
    prefix="SNR Sensing | "+task+" | "+obj.case;
  }else if(task==="airy-128-v1"&&size<=1024&&(raw.match(/:/g)||[]).length===4){
    const book=await load("audits/airy.json");
    value=airyCheck(obj,book,await load(book.data),eligible).value;
    prefix="SNR Airy | "+task+" | "+obj.case;
  }else if(task==="ris-300-v1"&&size<=1024&&(raw.match(/:/g)||[]).length===7){
    const data=await load("audits/ris.json"),slice=await load(data.data);
    value=risCheck(obj,data,slice,eligible).value;
    prefix="SNR RIS | "+task+" | "+obj.case;
  }else if(task==="senf-lobes-v1"&&size<=512&&(raw.match(/:/g)||[]).length===3){
    const data=await load("audits/senf.json");
    const files=document.getElementById(eligible?"senfSubmitFiles":"senfVerifyFiles").files;
    value=senfCheck(obj,await senfRead(files,data.sha256)).value;
    const row=data.cases.find(x=>x.id===obj.case);
    if(value<=(eligible?row.best?.value??row.floor:row.floor))throw Error("threshold");
    prefix="SNR SENF | "+task+" | "+obj.case;
  }else if((task==="crb-design-v2"||task==="nf-design-v2")&&size<=512&&(raw.match(/:/g)||[]).length===4){
    value=designCheck(obj).value;
    if(eligible){
      const book=await load(task==="crb-design-v2"?"audits/crb.json":"audits/assumptions.json");
      const row=book.cases.find(c=>c.id===obj.case);
      if(value<=(row.best?.value??row.floor))throw Error("threshold");
    }
    prefix="SNR Design | "+task+" | "+obj.case;
  }else if(task==="nf-assumptions-v1"&&size<=1024&&(raw.match(/:/g)||[]).length===4){
    value=assumptionCheck(obj).ppm;
    if(value<=0||eligible)throw Error("threshold");
    prefix="SNR Assumption | "+task+" | "+obj.case;
  }else if(task==="crb-array-v1"&&size<=1024&&(raw.match(/:/g)||[]).length===4){
    value=crbCheck(obj).ppm;
    if(value<=0||eligible)throw Error("threshold");
    prefix="SNR CRB | "+task+" | "+obj.distance;
  }else if(task==="sim-rs-v1"&&Object.keys(obj).length===3&&(raw.match(/:/g)||[]).length===3){
    const data=await load("audits/rs.json"),result=checkWitness(data,obj.layer,obj.mask);
    value=result.ppm;
    if(!result.stable||value<data.min_ppm||
      (eligible&&value<=data.tracks.find(row=>row.layer===obj.layer).best))throw Error("threshold");
    prefix="SNR Diffraction | "+task+" | L"+obj.layer;
  }else throw Error("format");
  if(eligible&&values){
    const board=await load(task+"/board.json");
    if(task==="pilot64-v1"){
      if(board.entries.some(row=>row.pilots.join()===values.join()))throw Error("duplicate");
    }else{
      const k=fieldByTask[task];
      const meta=(await load("problems.json")).problems.find(row=>row.task===task);
      if(meta.direction==="max"?value<meta.reference:value>meta.reference)throw Error("threshold");
      const key=keyOf(k,values);
      if([board.baseline,...board.entries].some(row=>keyOf(k,row[k])===key))throw Error("duplicate");
    }
  }
  const body=JSON.stringify(obj,Object.keys(obj).sort()),digest=(await checksum(body)).slice(0,20);
  return {task,value,digest,body,title:prefix+" | "+digest};
}

"use strict";
// Parse only the documented protocol. GitHub owns identity and time.
function parseSession(item,repo,hub){
  if(!item||item.issue_url!=="https://api.github.com/repos/"+repo+"/issues/"+hub||
      typeof item.body!=="string"||item.body.length>120||!Number.isSafeInteger(item.id)||item.id<1)return null;
  const m=/^SNRQ1 \| (array27-v1|labs451-v1|del16-v1|pilot64-v1) \| seed ([0-9]{1,10}) \| ([0-9]{1,6})\/([0-9]{1,6}) \| (running|checking|finished|released)$/.exec(item.body);
  const login=item.user?.login;
  if(!m||typeof login!=="string"||!/^[a-zA-Z0-9][a-zA-Z0-9-]{0,38}$/.test(login))return null;
  if(typeof item.updated_at!=="string"||!/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ$/.test(item.updated_at))return null;
  const updated=Date.parse(item.updated_at)/1000;
  const seed=+m[2],done=+m[3],total=+m[4],state=m[5];
  if(!Number.isFinite(updated)||seed>=2**32||!total||done>total||total>500000||
     (["finished","checking"].includes(state)&&done!==total))return null;
  return {task:m[1],id:item.id,user:login.toLowerCase(),seed,done,total,state,updated};
}
function sessionView(rows,now,ttl){
  const reserved=new Set(),active={},view=[];
  for(const r of [...rows].sort((a,b)=>a.id-b.id)){
    let phase=r.state;
    if(["running","checking"].includes(phase)){
      const key=r.task+"/"+r.seed;
      if(now-r.updated>=ttl||now-r.updated < -30)phase="expired";
      else if(reserved.has(key))phase="conflict";
      else {reserved.add(key);active[r.task]=(active[r.task]||0)+1}
    }
    view.push({...r,phase,online:phase==="running"||phase==="checking"});
  }
  view.sort((a,b)=>Number(b.online)-Number(a.online)||b.updated-a.updated||b.id-a.id);
  return {view,active,count:reserved.size};
}
if(typeof module!=="undefined")module.exports={parseSession,sessionView};

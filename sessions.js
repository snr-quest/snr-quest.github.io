"use strict";
// Parse only the documented protocol. GitHub owns identity and time.
function parseSession(item,repo,hub){
  if(!item||item.issue_url!=="https://api.github.com/repos/"+repo+"/issues/"+hub||
      typeof item.body!=="string"||item.body.length>120||!Number.isSafeInteger(item.id)||item.id<1)return null;
  const m=/^SNRQ1 \| (array27-v1|labs451-v1|del16-v1|pilot64-v1|sim-rs-v1|mw-v1|crb-v1|es-v1|cd-v1|crb-array-v1|nf-assumptions-v1|crb-design-v2|nf-design-v2|senf-lobes-v1|ris-300-v1|airy-128-v1|error-sensing-v2|window-energy-v1) \| (seed|case|audit|lemma|study|design|focus|mirror|shadow|residual|energy) ([0-9]{1,10}) \| ([0-9]{1,6})\/([0-9]{1,6}) \| (running|checking|finished|released)$/.exec(item.body);
  const login=item.user?.login;
  if(!m||typeof login!=="string"||!/^[a-zA-Z0-9][a-zA-Z0-9-]{0,38}$/.test(login))return null;
  if(typeof item.updated_at!=="string"||!/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ$/.test(item.updated_at))return null;
  const updated=Date.parse(item.updated_at)/1000;
  const seed=+m[3],done=+m[4],total=+m[5],state=m[6];
  if(!Number.isFinite(updated)||seed>=2**32||!total||done>total||total>500000||
     (["finished","checking"].includes(state)&&done!==total))return null;
  const branch=m[2]==="case",audit=m[2]==="audit";
  if(audit!==(m[1]==="sim-rs-v1")||(audit&&(seed<2||seed>10)))return null;
  const lemma=m[2]==="lemma",crb=m[1]==="crb-v1",es=m[1]==="es-v1",cd=m[1]==="cd-v1";
  if(lemma!==(m[1]==="mw-v1"||crb||es||cd)||(lemma&&(seed<1||seed>(es?28:cd?16:crb?12:18)||total!==1)))return null;
  const design=m[2]==="design",near=m[1]==="nf-design-v2";
  if(design!==(near||m[1]==="crb-design-v2")||(design&&(seed<1||seed>(near?6:3)||total>2000)))return null;
  const study=m[2]==="study";
  if(study!==(m[1]==="nf-assumptions-v1")||(study&&(seed<1||seed>16||total<2||total>100000)))return null;
  const focus=m[2]==="focus";
  if(focus!==(m[1]==="senf-lobes-v1")||(focus&&(seed<1||seed>4||total>20000)))return null;
  const mirror=m[2]==="mirror";
  if(mirror!==(m[1]==="ris-300-v1")||(mirror&&(seed<1||seed>4||total>961)))return null;
  const shadow=m[2]==="shadow";
  if(shadow!==(m[1]==="airy-128-v1")||(shadow&&(seed<1||seed>8||total>5000)))return null;
  const residual=m[2]==="residual";
  if(residual!==(m[1]==="error-sensing-v2")||(residual&&(seed<1||seed>4||total>5000)))return null;
  const energy=m[2]==="energy";
  if(energy!==(m[1]==="window-energy-v1")||(energy&&(seed<1||seed>6||total>2000)))return null;
  const label=energy?"C"+["90","95","99"][(seed-1)%3]+((seed-1)%6<3?"Q":"R"):null;
  const key=design?(near?"AW":"C")[Math.floor((seed-1)/3)]+[32,64,128][(seed-1)%3]:energy?label:residual?["C04","C06","C08","C09"][seed-1]:shadow?["C70","C75","C80","C83","R70","R75","R80","R83"][seed-1]:mirror?["C08","C10","C12","C15"][seed-1]:focus?["F00","F15","F30","F45"][seed-1]:study?"GPAW"[Math.floor((seed-1)/4)]+["32","64","128","ALL"][(seed-1)%4]:lemma?(es?"ES":cd?"ED":crb?"CR":"MW")+String(seed).padStart(2,"0"):audit?"L"+seed:seed;
  if(branch&&(m[1]!=="del16-v1"||seed<1||seed>1140))return null;
  return {task:m[1],id:item.id,user:login.toLowerCase(),seed:branch?"B"+String(seed).padStart(4,"0"):key,done,total,state,updated};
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

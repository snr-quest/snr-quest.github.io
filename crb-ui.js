"use strict";
let track=DATA.tracks.find(x=>x.distance===Number(new URLSearchParams(location.search).get("r")))||DATA.tracks[0];
let pair,move=null;
function loadPair(row,base=false){
  track=row;
  const x=(!base&&row.best?.candidate)||row.reference;
  pair={...x,a:[...x.a],b:[...x.b]};
  move=null;
  if(location.protocol!=="file:"){
    const u=new URL(location.href);
    u.searchParams.set("r",track.distance);
    history.replaceState(null,"",u);
  }
  $("joinManual").hidden=true;note("joinFeedback","");
  render();
}
function tap(k,i){
  const row=pair[k];
  if(row.includes(i)){
    move=move?.key===k&&move.site===i?null:{key:k,site:i};
  }else if(move?.key===k){
    row[row.indexOf(move.site)]=i;row.sort((a,b)=>a-b);
    move=null;
  }else{
    note("moveHint",t("先选这一行的实心点。","Select a filled dot in this row first."));
    return;
  }
  render();
  document.getElementById("cr-"+k+i).focus({preventScroll:true});
}
function drawSites(){
  $("sites").replaceChildren();
  for(const key of ["a","b"]){
    const row=node("div","crStrip "+key);
    row.append(node("b","",key.toUpperCase()));
    const dots=node("div","crDots");
    for(let i=0;i<=32;i++){
      const active=pair[key].includes(i),button=node("button",active?"filled":"");
      button.id="cr-"+key+i;
      button.title=key.toUpperCase()+" · "+i+" · "+i/2+"λ"+(active?t(" · 已选"," · Active"):t(" · 空位"," · Vacant"));
      button.setAttribute("aria-label",button.title);
      button.setAttribute("aria-pressed",String(move?.key===key&&move.site===i));
      button.disabled=i===0||i===32;
      button.append(node("span","",i));
      button.onclick=()=>tap(key,i);
      dots.append(button);
    }
    row.append(dots);$("sites").append(row);
  }
  note("moveHint",move?move.key.toUpperCase()+" · "+move.site+t(" 已选中，请点同行空位。"," selected. Choose a vacant site in this row."):t("两端固定在 0 和 32。","Sites 0 and 32 are fixed."));
}
function render(){
  translate();
  $("distances").replaceChildren();
  for(const row of DATA.tracks){
    const button=node("button","mono","R = "+row.distance+"λ");
    button.setAttribute("aria-pressed",String(row===track));
    button.onclick=()=>loadPair(row);
    $("distances").append(button);
  }
  drawSites();
  const v=crbCheck(pair),best=track.best?.value??track.floor;
  const percent=x=>(x/10000).toFixed(4)+"%";
  for(const [prefix,values] of [["q",v.quadratic],["s",v.spherical]]){
    for(let i=0;i<2;i++){
      const id=prefix+(i?"b":"a");
      note(id,values[i].toExponential(5));
      $(id).classList.toggle("tighter",values[i]<values[1-i]);
    }
  }
  note("margins",t("二阶模型中 A 的优势 ≥ ","A under quadratic ≥ ")+percent(v.first)+t(" · 球面波模型中 B 的优势 ≥ "," · B under spherical ≥ ")+percent(v.second));
  note("trackName","R = "+track.distance+"λ");
  note("margin",percent(v.ppm));
  note("crStatus",v.ppm>best?t("新纪录候选 · 可提交","New record candidate · Eligible"):
    v.ppm>0?t("确认反转 · 未超过记录","Reversal confirmed · No new record"):
    t("未确认指定方向的反转","Requested reversal unconfirmed"));
  note("bestMark",t("当前最佳 ","Record ")+percent(best)+"  ·  "+best+" ppm");
  note("author",t("基准 ","Reference ")+percent(track.floor)+" · "+DATA.records.filter(r=>r.distance===track.distance).length+t(" 次改进"," improvements"));
  if(track.best)addReceipt($("author"),track.best);
  note("candidate",JSON.stringify(pair));
  note("localCmd","python -I crb.py --distance "+track.distance+" --trials 12000");
}
$("swap").onclick=()=>{[pair.a,pair.b]=[pair.b,pair.a];move=null;render()};
$("loadRef").onclick=()=>loadPair(track,true);
$("loadBest").onclick=()=>loadPair(track);
const crLink=$("joinLink").href;
const scope=()=>"MA-003 · R = "+track.distance+"λ · ";
$("joinCopy").onclick=()=>copyClaim(crLink,scope(),scope()+joinPrompt(crLink));
$("copyLocal").onclick=()=>copyClaim(crLink,scope(),scope()+t("请读 "+crLink+" 并在本地寻找更大的反转幅度，返回候选 JSON 和验算结果。禁止认领或公开提交。","Read "+crLink+" and search locally for a stronger reversal. Return candidate JSON and verification. No claims or public writes."));
loadPair(track);

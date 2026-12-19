"use strict";
// Both near-field pages expose pair, move and render for the site editor.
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
  note("moveHint",move?move.key.toUpperCase()+" · "+move.site+t(" 已选中，请点同行空位。"," selected. Choose a vacant site in this row."):t("点实心阵元，再点空位移动它。两端固定。","Select a filled dot, then an empty site. Endpoints are fixed."));
}

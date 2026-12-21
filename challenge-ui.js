"use strict";
function showChallenges(describe,load){
  note("queue",DATA.records.length+t(" 项挑战已验算 ↓"," verified challenges ↓"));
  const list=$("pairs");
  list.replaceChildren();
  if(!DATA.records.length)note("pairs",t("暂无公开挑战。试试上方的示例，搜索第一个达标结果。","No public challenges yet. Start with the example and search for the first qualifying result."));
  for(const r of DATA.records.slice().reverse()){
    const row=node("div","pair"),link=node("a","","#"+r.issue+" · @"+r.user+(r.agent?" · Agent #"+r.agent:""));
    link.href=repoURL+"/issues/"+r.issue;
    const button=node("button","",t("载入挑战","Load challenge"));
    button.onclick=()=>{
      load(r);
      document.querySelector(".crEditor").scrollIntoView({block:"start"});
    };
    row.append(link,node("span","mono",r.case+" · "+describe(r)),button);
    list.append(row);
  }
}

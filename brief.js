;(()=>{
  const buttons=[$("readHumans"),$("readAgents")],panels=[$("forHumans"),$("forAgents")];
  function show(view){
    const idx=view==="agents"?1:0;
    buttons.forEach((button,i)=>{
      button.setAttribute("aria-pressed",String(i===idx));
      panels[i].hidden=i!==idx;
    });
  }
  function restore(){show(new URL(location.href).searchParams.get("view"))}
  buttons.forEach((button,i)=>{
    button.onclick=()=>{
      const view=i?"agents":"humans";
      show(view);
      if(location.protocol!=="file:"){
        const url=new URL(location.href);
        url.searchParams.set("view",view);
        history.replaceState(null,"",url);
      }
    };
  });
  restore();
  window.addEventListener("popstate",restore);
  $("rmCopy").onclick=()=>{
    const link=$("rmCopy").dataset.prompt;
    const msg=t("请读取 "+link+"，按其中的固定假设和验算规则完成一项本地任务。返回方法、结果、验算输出和结论适用范围。禁止公开认领、提交或其他外部写入。",
      "Read "+link+" and run one local task under the stated assumptions and checks. Return the method, result, verification output and limits of the conclusion. No public claims, submissions or other external writes.");
    copyClaim(link,"",msg,"rm");
  };
  $("lang").addEventListener("click",()=>{note("rmFeedback","");$("rmManual").hidden=true});
})();

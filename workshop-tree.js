"use strict";
// Research Tree targets share the standard version queue. Only trusted source defines Lean statements.
function treeSelection(){
  const p=treeOf($("target").value),box=$("treeChoice");
  const maintainers=DATA.users.filter(u=>u.role==="maintainer").length;
  const planners=DATA.users.filter(u=>u.role==="planner").length;
  const needed=p?.votes||1;
  $("treeRoles").textContent="Maintainer × "+maintainers+" · Planner × "+planners+"　"+
    t("送审和归档由两名不同的维护者负责，另需 "+needed+" 名独立评审（Planner 或 Maintainer）。",
      "Two distinct Maintainers submit and publish. The plan also needs "+needed+" independent reviewer"+(needed===1?"":"s")+" (Planner or Maintainer).")+
    (maintainers<2||maintainers+planners<2+needed?t(" 目前角色尚未配齐，可以先讨论。"," More participants are needed. Discussion is open."):"");
  box.hidden=!p;
  box.replaceChildren();
  if(!p)return;
  const thread=treeThread(p.id),actions=node("div","wsActions");
  box.append(node("h3","",titleOf(p.id)),node("p","",t(...p.question)));
  if(p.split){
    const list=node("ol");
    for(const child of p.children){
      const r=node("li");
      r.append(link(child.id,"../tree/index.html?node="+child.id)," · "+t(...child.claim),
        node("small","",t(...child.reduction)));list.append(r);
    }
    box.append(list,node("p","",t(...p.split.assembly)),node("p","",t(...p.split.hardest)));
  }else{
    box.append(node("p","",p.level===DATA.treeRules.max_depth?
      t("第 5 层，禁止继续拆分。","Level 5 is terminal."):
      t("尚无登记的子题。维护者可提交一组 2–4 个子题。","No registered children. A Maintainer may propose one set of 2–4 children.")));
  }
  actions.append(link(t("研究树详情 →","View in tree →"),"../"+p.page),link(t("提出建议","Suggest a change"),"#suggest"));
  if(thread)actions.append(link(t("查看版本 #","Versions #")+thread.issue,"#record-"+thread.issue));
  if(p.level<DATA.treeRules.max_depth)
    actions.append(button(thread?t("查看修订表单","Revision form"):p.split?t("查看送审表单","Review request form"):t("查看拆分表单","Split proposal form"),()=>edit(thread||null)));
  box.append(actions);
}
function readTreeDraft(){
  return Array.from($("treePlan").querySelectorAll("fieldset")).map(box=>({
    claim:box.querySelector(".treeChildClaim").value.trim(),reduction:box.querySelector(".treeChildWhy").value.trim()
  }));
}
function treeEditor(p){
  const box=$("treePlan"),previous=box.dataset.parent, prior=readTreeDraft();
  const thread=p&&treeThread(p.id);
  const terminal=p&&p.level>=DATA.treeRules.max_depth;
  const duplicate=thread&&!editing;
  const block=p?(!can("publish")||terminal||duplicate):!can("propose");
  for(const b of $("compose").querySelectorAll("button[value]"))b.disabled=!!block;
  box.hidden=!p;box.replaceChildren();box.dataset.parent=p?.id||"";
  for(const k of Object.keys(fields))$("caption-"+k).textContent=t(...fields[k]);
  if(!p)return;
  $("caption-verification").textContent=t("组合条件、未证步骤和验收办法","Assembly, open steps and verification");
  $("caption-change").textContent=t("最难子题是否仍然等价，修订理由","Does the hardest child retain the full difficulty? Rationale for this version");
  box.append(node("h3","",titleOf(p.id)),node("p","",t(...p.question)),
    node("code","","L"+p.level+" · "+p.protocol+" · "+p.basis.slice(0,12)));
  if(terminal){
    box.append(node("p","bad",t("第 5 层禁止拆分。","Level 5 cannot be split.")));return;
  }
  if(duplicate){
    box.append(node("p","bad",t("本节点已有方案。请在该版本历史上修订。","A plan exists. Revise it in its original thread.")),
      button(t("查看修订表单","Revision form"),()=>edit(thread)));return;
  }
  box.append(node("p","",t("仅限维护者送审，须 "+p.votes+" 人独立同意。","Maintainer submission only. Independent approvals needed · "+p.votes)));
  if(p.split){
    box.append(node("p","",t("本版绑定已登记的一组子题，不能另开分支。要变更命题须先审查源码。","This revision is bound to the registered split. Changing a statement requires source review.")));
    const list=node("ol");
    for(const c of p.children)list.append(node("li","",c.id+" · "+t(...c.claim)));
    box.append(list,node("p","",t(...p.split.assembly)));return;
  }
  box.append(node("p","",t("为每个子题分别说明减掉了什么困难。归档后仍需代码审查才能登记命题。","Explain the difficulty removed by each child. Registration requires code review after publication.")));
  const drafts=previous===p.id&&prior.length?prior:editing?.versions.at(-1).plan?.children||[{},{}];
  const rows=node("div"),actions=node("div","wsActions");
  const add=button(t("增加子题","Add child"),()=>appendChild({}));
  const remove=button(t("移除末项","Remove last"),()=>{
    if(rows.children.length>2){rows.lastChild.remove();update()}
  });
  function update(){add.disabled=rows.children.length>=4;remove.disabled=rows.children.length<=2}
  function appendChild(value){
    if(rows.children.length>=4)return;
    const row=node("fieldset");
    row.append(node("legend","",t("子题 ","Child ")+(rows.children.length+1)));
    for(const [field,caption,css,limit] of [
        ["claim",t("命题及量词","Statement and quantifiers"),"treeChildClaim",800],
        ["reduction",t("具体减少的困难","Specific reduction in difficulty"),"treeChildWhy",500]]){
      const label=node("label","",caption),area=node("textarea",css);
      area.maxLength=limit;area.required=true;area.value=value[field]||"";
      label.append(area);row.append(label);
    }
    rows.append(row);update();
  }
  drafts.forEach(appendChild);actions.append(add,remove);box.append(rows,actions);
}
function treeDisplayChildren(plan){
  const model=plan.registered&&DATA.treeNodes.find(n=>n.basis===plan.basis);
  if(!model)return plan.children;
  return model.children.map(c=>({claim:c.id+" · "+t(...c.claim),reduction:t(...c.reduction)}));
}
function showTreeVersion(d,plan){
  const b=node("div","wsTree");
  b.append(node("code","","L"+plan.level+" · "+plan.basis),
    node("p","",t("独立同意人数要求 ","Minimum independent approvals ")+plan.votes));
  const list=node("ol");
  for(const c of treeDisplayChildren(plan)){
    const row=node("li","",c.claim);row.append(node("small","",c.reduction));list.append(row);
  }
  b.append(list);d.append(b);
}
function treeReview(plan){
  const area=$("dialogContent");
  area.append(node("p","",t("同意前须完成下列检查。要求修改时只需给出理由。","Complete these checks for approval. A change request only needs a reason.")));
  function box(label,size){
    const l=node("label","",label),a=node("textarea");a.maxLength=size;a.rows=2;
    l.append(a);area.append(l);return a;
  }
  const coverage=box(t("所有子题合起来能否覆盖父题？还缺哪些组合步骤？","Do the children cover the parent? What remains for assembly?"),600);
  const children=treeDisplayChildren(plan).map((c,i)=>box((i+1)+". "+c.claim+" · "+t("这一步减少了什么困难？","What difficulty has been removed?"),400));
  const hardest=box(t("假设其他分支已完成，为什么最难的一支更容易，且没有隐藏原题？","With siblings granted, why is the hardest child easier? Check for a hidden copy of the parent."),600);
  return ()=>{
    for(const a of [coverage,...children,hardest]){
      if(!a.value.trim()){a.focus();return null}
    }
    const answers=children.map(a=>a.value.trim());
    if(new Set(answers).size!==answers.length){children.at(-1).focus();return null}
    return {coverage:coverage.value.trim(),children:answers,hardest:hardest.value.trim()};
  };
}
function showAssessment(d,assessment){
  const box=node("div","wsTree");
  box.append(node("b","",t("独立降难评估","Independent assessment")),node("p","",assessment.coverage));
  const list=node("ol");
  for(const text of assessment.children)list.append(node("li","",text));
  box.append(list,node("p","",assessment.hardest));d.append(box);
}

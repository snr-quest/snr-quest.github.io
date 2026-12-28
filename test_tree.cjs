"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict"),{createHash}=require("node:crypto");
const read=path=>fs.readFileSync("_site/"+path,"utf8");
const json=path=>JSON.parse(read(path));
const embedded=path=>JSON.parse(read(path).match(/<script>const DATA=(.*?);<\/script>/)[1]);
const catalog=json("problems.json"),route=catalog.research_tree,tree=json(route.manifest);
const book=json(tree.library),workshop=json(tree.workshop),ed=json("formal/edges.json");
assert.deepEqual(route,json("roadmap.json").research_tree);
assert.equal(tree.revision,book.revision);
assert.equal(ed.research_tree,route.manifest);
assert.equal(book.research_tree.manifest,route.manifest);
assert.equal(tree.rules.max_depth,5);
assert.equal(tree.rules.split_limit,1);
assert.deepEqual(Object.keys(tree.roots),["CD-004","CD-005","CD-008","CD-009","CD-010"]);
const page=route.page+"index.html";
const live=embedded(page);
for(const key of Object.keys(tree))assert.deepEqual(live[key],tree[key]);
for(const p of ["formalization/index.html","workshop/index.html","formal/edges.html","library/index.html"]){
  assert.ok(read(p).includes("tree/index.html"),p);
}
for(const file of [page,"workshop/index.html","library/index.html"]){
  const html=read(file);
  assert.doesNotMatch(html,/@SNR_REPO@|@SNR_SITE@|@JOIN_URL@/);
  for(const m of html.matchAll(/<script>([\s\S]*?)<\/script>/g))new Function(m[1]);
}
assert.ok(!read(page).includes('id="rtDialog"')&&!read(page).includes('rtSubmitForm'));
assert.ok(read(page).includes('rtDot is-proved'));
assert.equal(Object.keys(tree.nodes).length,105);
assert.equal(Object.keys(tree.proof_targets).length,140);
assert.equal(new Set(Object.values(tree.proof_targets).map(r=>r.brief)).size,140);
assert.equal(new Set(Object.values(tree.proof_targets).map(r=>r.page)).size,140);
const practice=new Set(["CD-008-A2","CD-005-XL-JOIN","CD-005-XH-JOIN",...["","-A","-B","-C","-C3","-D"].map(s=>"CD-008"+s+"-JOIN")]);
for(const suffix of "A A1 A2 A3 B1 B11 B12 B22 C13 JOIN A-JOIN B-JOIN B1-JOIN B2-JOIN C-JOIN C1-JOIN C2-JOIN".split(" "))practice.add("CD-009-"+suffix);
for(const suffix of "A1 A11 A12 A21 A22 B1 B11 B12 B2 B4 C14 D3 JOIN A-JOIN A1-JOIN A2-JOIN B-JOIN B1-JOIN C-JOIN C1-JOIN D-JOIN".split(" "))practice.add("CD-010-"+suffix);
assert.ok(read(page).includes('id="rtJump"')&&read(page).includes('aria-controls="rtGraph"'));
for(const [tid,pt] of Object.entries(tree.proof_targets)){
  const brief=read(pt.brief);
  assert.ok(read(route.join).includes(pt.brief)&&read(route.join).includes(tid+" · "+pt.status+" · "));
  assert.equal(pt.submissions,!pt.proof);
  const url=new URL(pt.page,"https://snr-quest.github.io");
  assert.equal(url.searchParams.get("node"),pt.node);
  assert.equal(url.searchParams.get("target")??pt.node,tid);
  assert.equal(pt.brief,"tree/"+tid+".txt");
  for(const field of ["question","scope"]){
    assert.equal(pt[field].length,2);
    assert.ok(pt[field].every(s=>s.trim().length>10)&&brief.includes(pt[field][1]));
  }
  assert.ok(brief.includes("Target ID · "+tid+"\n")&&brief.includes("Exact goal · "+pt.goal+"\n"));
  assert.ok(brief.includes(pt.basis)&&brief.includes(pt.page)&&brief.includes(pt.starter));
  if(pt.proof){
    const artifact=book.research_tree.proofs.find(p=>p.id===tid);
    assert.equal(artifact.page,pt.page);
    assert.equal(artifact.issue,pt.proof.issue);
    assert.ok(!brief.includes("--submit")&&brief.includes("Do not resubmit")&&brief.includes(pt.proof.proof));
    assert.ok(read(pt.proof.proof).includes(pt.goal));
  }else{
    assert.ok(brief.includes("explicit permission"));
    assert.ok(brief.includes("Local check · python -I tree_proofs.py check "+tid+" proof.txt\n"));
  }
  assert.match(pt.basis,/^[0-9a-f]{64}$/);
  assert.equal(pt.practice,practice.has(tid),tid);
  assert.equal(pt.points>0,!pt.practice,tid);
  assert.ok(brief.includes(pt.practice?"Practice · no points":"Original "+pt.points+" pts"));
  const source=pt.source||tree.roots[pt.root].tree_source;
  assert.ok(read(pt.starter).includes("import "+source.split("/").at(-1).slice(0,-5)+"\n"));
  assert.ok(read(pt.starter).includes(pt.goal),tid);
}
assert.equal(tree.roots["CD-005"].joint_target.id,"CD-005-JOINT");
assert.equal(tree.roots["CD-005"].joint_target.points,400);
for(const [src,digest] of Object.entries(tree.sha256)){
  assert.equal(digest,createHash("sha256").update(read(src)).digest("hex"));
  assert.equal(read(src),fs.readFileSync(src,"utf8").replace(/\r\n/g,"\n"));
}
const lean=read(tree.source);
assert.doesNotMatch(lean,/^\s*(?:axiom|theorem|lemma|example|unsafe|opaque)\b|\b(?:sorry|admit)\b/m);
assert.match(lean,/def Joint : Prop := ∃ t, valid t ∧ Switch t ∧ Localize t ∧ Budget t/);
for(const [key,c] of Object.entries(tree.roots)){
  const target=json(c.original.replace(/\.html$/,".json"));
  assert.equal(target.target,tree.nodes[key].target);
  assert.equal(target.research_tree.root,key);
  const byRoot=Object.values(tree.proof_targets).filter(pt=>pt.root===key);
  assert.equal(target.research_tree.total_targets,byRoot.length);
  assert.equal(target.research_tree.verified_targets,byRoot.filter(pt=>pt.proof).length);
  assert.deepEqual(target.research_tree.open_targets,byRoot.filter(pt=>!pt.proof).map(pt=>pt.id));
  assert.deepEqual(target.research_tree.proof,tree.proof_targets[key].proof);
  assert.equal(target.research_tree.basis,tree.proof_targets[key].basis);
  const standalone=["CD-008","CD-009","CD-010"].includes(key);
  assert.deepEqual(ed.reference_projects.find(p=>p.id===c.project),standalone?undefined:catalog.discoveries.find(p=>p.id===c.project));
  if(standalone){
    const mod=({"CD-008":"MiLAC","CD-009":"ISAC","CD-010":"AirCalibration"})[key];
    assert.ok(read(target.page).includes(mod+"Tree.lean"));
    assert.equal(byRoot.length,({"CD-008":30,"CD-009":32,"CD-010":40})[key]);
    assert.equal(c.tree_source,"formal/"+mod+"Tree.lean");
    assert.deepEqual(c.proof_sources,[c.tree_source,"formal/"+mod+".lean"]);
    if(key==="CD-010"){
      assert.equal(byRoot.filter(pt=>pt.practice).length,21);
      assert.equal(byRoot.filter(pt=>pt.kind==="join").length,9);
      assert.equal(byRoot.filter(pt=>pt.points>0).length,19);
      assert.equal(tree.nodes[key].points,500);
      assert.deepEqual(tree.nodes[key].children,["CD-010-A","CD-010-B","CD-010-C","CD-010-D"]);
      for(const code of ["B2","A11","B11","C11"]){
        assert.ok(read(target.page).includes("node=CD-010-"+code));
        assert.equal(tree.proof_targets["CD-010-"+code].points,code==="C11"?80:0);
      }
    }
    if(key==="CD-009"){
      assert.equal(byRoot.filter(pt=>pt.practice).length,17);
      assert.equal(byRoot.filter(pt=>pt.kind==="join").length,8);
      assert.equal(byRoot.filter(pt=>pt.points>0).length,15);
      assert.equal(tree.nodes[key].points,500);
      assert.deepEqual(tree.nodes[key].children,["CD-009-A","CD-009-B","CD-009-C"]);
      for(const code of ["A1","B11","B22","C13"]){
        assert.ok(read(target.page).includes("node=CD-009-"+code));
        assert.ok(tree.proof_targets["CD-009-"+code].practice);
      }
    }
    for(const file of c.proof_sources){
      const statements=read(file).replace(/\/-[\s\S]*?-\//g,"");
      assert.doesNotMatch(statements,/^\s*(?:axiom|theorem|lemma|example|unsafe|opaque)\b|\b(?:sorry|admit|by)\b/m);
    }
  }
  assert.ok(read(target.page).includes('class="btn rtBtn" href="../'+tree.nodes[key].page+'"'));
  assert.ok(read(target.page).includes('id="copyPromptTop"')&&read(target.page).includes('id="copyTarget"'));
  assert.ok(read(target.page).includes("Copy Agent prompt")&&read(target.page).includes("一键复制 Agent 提示词"));
  for(const tok of ["__HERO_AGENT__","__AGENT_NOTE__","__COPY_ZH__","__COPY_EN__"])assert.ok(!read(target.page).includes(tok));
  const targetData=embedded(target.page);
  assert.equal(targetData.treeCase,key);
  assert.ok(targetData.treeBrief.endsWith("tree/"+key+".txt"));
  assert.ok(targetData.treeIndex.endsWith("tree/index.json"));
  assert.ok(read(target.join).includes(tree.nodes[key].brief));
  assert.ok(read(route.join).includes(tree.nodes[key].brief));
  const summary=book.research_tree.roots.find(x=>x.id===key);
  const rows=Object.values(tree.nodes).filter(r=>r.root===key);
  assert.equal(summary.nodes,rows.length);
  assert.equal(summary.depth,Math.max(...rows.map(r=>r.level)));
  assert.equal(summary.verified,summary.prerequisites.filter(id=>tree.prerequisites[id].evidence).length);
  assert.equal(summary.direct_uses,tree.compiler_uses.filter(r=>summary.prerequisites.includes(r.target)).length);
}
const plans=workshop.treeNodes;
assert.equal(plans.length,Object.keys(tree.nodes).length);
for(const [key,n] of Object.entries(tree.nodes)){
  const lean=read(n.tree_source||tree.roots[n.root].tree_source);
  assert.ok(["open","verified"].includes(n.status),key);
  assert.equal(n.status==="verified",Boolean(n.proof),key);
  assert.equal(n.submissions,!n.proof);assert.equal(n.points>0,!practice.has(key),key);
  assert.match(n.proof_basis,/^[0-9a-f]{64}$/);
  assert.ok(read(n.starter).includes(n.proof_goal),key);
  const plan=plans.find(p=>p.id==="tree:"+key);
  assert.equal(plan.basis,n.basis);
  assert.equal(plan.level,n.level);
  assert.deepEqual(plan.children.map(p=>p.id),n.children);
  assert.match(n.basis,/^[0-9a-f]{64}$/);
  assert.ok(read(n.brief).includes(n.target)&&read(n.brief).includes(n.basis));
  const declFiles=[n.tree_source,tree.roots[n.root].tree_source,...(tree.roots[n.root].extra_tree_sources||[]),tree.roots[n.root].source]
    .filter((v,i,a)=>v&&a.indexOf(v)===i).map(read);
  for(const text of n.declarations){
    assert.ok(declFiles.some(src=>src.includes(text)));
    assert.ok(read(n.brief).includes(text));
  }
  assert.equal(n.path.length,n.level);
  assert.equal(n.level<=tree.rules.max_depth,true);
  if(n.parent){
    assert.ok(tree.nodes[n.parent].children.includes(key));
    assert.deepEqual(n.path,[...tree.nodes[n.parent].path,key]);
    assert.ok(lean.includes("#check "+n.target+"\n"));
  }
  if(n.split){
    const joinLean=read(tree.proof_targets[n.split.join_id].source);
    assert.ok(joinLean.includes("#check "+n.split.join+"\n"));
    assert.ok(read(n.brief).includes(n.split.join));
    assert.ok(n.children.length>=2&&n.children.length<=4);
    assert.equal(n.split.join_id,key+"-JOIN");
    assert.equal(n.split.join_points>0,!practice.has(n.split.join_id),key);
    assert.ok(read(n.split.join_starter).includes(n.split.join),key);
  }
  for(const id of n.prerequisites){
    assert.ok(!tree.nodes[id]);
    assert.ok(book.research_tree.links.some(e=>e.kind==="prerequisite"&&e.source===id&&e.target===key));
    assert.ok(tree.prerequisites[id].nodes.includes(key));
  }
}
const indexed=new Map(book.lemmas.map(r=>[r.id,r]));
assert.equal(indexed.size,book.lemmas.length);
const ledger=json("accounts.json");
assert.equal(ledger.proofs.length,book.lemmas.length);
for(const r of ledger.proofs){
  const accepted=indexed.get(r.id);
  assert.equal(accepted.issue,r.issue);
  assert.equal(accepted.task,r.task);
  assert.deepEqual(accepted.uses,r.uses||[]);
  assert.equal(accepted.practice,r.practice);
  assert.ok(read(accepted.proof).length);
  assert.ok(read(accepted.page.split("?")[0]).length);
  for(const d of accepted.uses)assert.ok(indexed.get(d).used_by.includes(r.id));
}
assert.equal(ed.tasks.length,Object.keys(tree.prerequisites).length);
for(const task of ed.tasks){
  const row=tree.prerequisites[task.id];
  assert.deepEqual(row.nodes,task.tree_nodes);
  assert.ok(row.nodes.length>0);
  assert.deepEqual(row.evidence,indexed.get(task.id)||null);
  assert.equal(!!row.evidence,!!task.result);
  if(task.result){
    assert.equal(row.evidence.page,row.page);
    assert.equal(row.evidence.project,"FL-005");
    assert.deepEqual(row.evidence.uses,task.result.uses||[]);
    assert.equal(row.evidence.issue,task.result.issue);
  }
}
assert.deepEqual(tree.compiler_uses,book.edges.filter(e=>e.kind==="lean"&&e.target.startsWith("ED")));
assert.ok(!book.edges.some(e=>e.kind==="prerequisite"));
const timing=read("formal/timing.html");
assert.ok(timing.includes("Copy agent link")&&!timing.includes('id="copyPromptTop"'));
console.log("Research Tree · "+plans.length+" nodes, "+Object.keys(tree.proof_targets).length+" proof briefs, "+ed.contributions.length+" verified prerequisites, "+
  tree.compiler_uses.length+" direct uses. Workshop, Library and Lean manifests agree.");

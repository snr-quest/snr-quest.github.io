// Test the deployed artifacts and the actual chart functions without a browser.
const assert=require("node:assert/strict"),fs=require("node:fs"),vm=require("node:vm");
const bytes=p=>fs.readFileSync("_site/"+p);
const read=p=>bytes(p).toString("utf8");
const json=p=>JSON.parse(read(p));
const g=json("discovery/index.json");
assert.equal(g.points,0);
assert.equal(g.kind,"reference");
assert.deepEqual(g,json("library/index.json").discoveries[0]);
assert.deepEqual(g,json("formal/focusing.json"));
for(const p of ["problems.json","audits/airy.json"])assert.equal(json(p).discoveries[0].manifest,"discovery/index.json");
for(const [p,digest] of Object.entries(g.sha256)){
  assert.equal(require("node:crypto").createHash("sha256").update(bytes(p)).digest("hex"),digest);
}
for(const p of ["numerical/index.html","audits/airy.html","formal/focusing.html"]){
  assert.ok(read(p).includes("discovery/index.html"));
}
for(const p of ["index.html","crb.html","sensing.html"]) assert.ok(read("formal/"+p).includes('href="focusing.html"'));
const lab=read("formal/focusing.html"),names=g.results.map(d=>d.id);
assert.equal(names.length,6);
for(const {id,statement,line,uses} of g.results){
  assert.ok(lab.includes('id="'+id+'"'));
  assert.ok(read(g.proof).split("\n").slice(line-1).join("\n").startsWith(statement+" := by"));
  assert.ok(uses.every(k=>names.includes(k)));
}
assert.deepEqual(g.results.find(d=>d.id==="robust_test").uses,["projected","anchored"]);
const html=read("discovery/index.html");
const profiles=json("discovery/profiles.json");
const chart=html.slice(html.indexOf("function longestRun("),html.indexOf("function inspect()"));
const screen=vm.runInNewContext(chart+";screen");
for(const d of Object.values(profiles)){
  for(const t of [.70,.75,.80,.83]){
    const r=screen(d,t);
    assert.ok(r.lower<=r.full&&r.full<=r.upper&&r.overlap<=r.full);
    assert.equal(r.truth.length,91);
    for(const row of [r.row,r.bare]){
      row.forEach((v,i)=>assert.ok(v==="unknown"||v===r.truth[i]));
    }
  }
}
const a=screen(profiles["35"],.8),b=screen(profiles.uniform,.8);
assert.deepEqual([a.overlap,a.lower,a.upper,a.full,b.lower,b.upper,b.full],[0,57,57,57,24,27,24]);
assert.equal(a.row.indexOf("pass"),34);
const near=screen({lo:[.8],hi:[.8],full:[.8],overlap:[.8]},.8);
assert.equal(near.row[0],"unknown");
assert.ok(g.sha256["discovery/C-CD-001-Robust-Focusing.zip"]);
console.log("C-CD-001-Robust-Focusing dependencies, artifacts and all 20 comparison cases verified.");

const sector=json("discovery/sector.json"),sectorHTML=read(sector.page);
assert.deepEqual(sector,json("library/index.json").discoveries[1]);
assert.equal(sector.points,0);
assert.equal(sector.formal,false);
assert.equal(sector.finite_checks.length,63);
assert.ok(read("formalization/index.html").includes(sector.page));
assert.ok(read("numerical/index.html").includes(sector.page));
assert.ok(read("discovery/index.html").includes("sector.html"));
for(const [p,digest] of Object.entries(sector.sha256)){
  assert.equal(require("node:crypto").createHash("sha256").update(bytes(p)).digest("hex"),digest);
}
const tools=vm.runInNewContext(sectorHTML.slice(sectorHTML.indexOf("function response(n,"),sectorHTML.indexOf("function render(){",sectorHTML.indexOf("function response(n,")))+";({response,ceiling})");
for (const n of [3,4,8,16,32,64,128]){
  for(const w of [.10,.2,.5,.75,.99,1]){
    const target=tools.ceiling(n,w);
    for(const t of [-w,0,w])assert.ok(Math.abs(tools.response(n,w,t)-target)<1e-12);
    for(let i=0;i<=100;i++)assert.ok(tools.response(n,w,i*w/100)>=target-1e-12);
  }
}
assert.ok(tools.response(4,1.5,1)<0.30);
assert.ok(sector.sha256["discovery/C-CD-002-Two-Output-Sector.zip"]);
console.log("C-CD-002-Two-Output-Sector artifacts and two-channel responses checked.");

const three=json("discovery/three.json"),threeHTML=read(three.page);
assert.deepEqual(three,json("library/index.json").discoveries[2]);
assert.equal(three.manifest,json("problems.json").discoveries[2].manifest);
assert.equal(three.points,0);
assert.equal(three.formal,false);
assert.equal(three.status,"open_conjecture");
assert.equal(three.evidence.cases,56);
assert.ok(read("numerical/index.html").includes(three.page));
for(const p of ["discovery/index.html",sector.page])assert.ok(read(p).includes('href="three.html"'));
for(const [p,digest] of Object.entries(three.sha256)){
  assert.equal(require("node:crypto").createHash("sha256").update(bytes(p)).digest("hex"),digest);
}
const rows=read(three.evidence.bounds).trim().split(/\r?\n/).slice(1);
assert.equal(rows.length,56);
for(const row of rows){
  const [n,w,lower,upper,gap]=row.split(",");
  assert.ok(threeHTML.includes(lower)&&threeHTML.includes(upper));
  assert.ok(+n>=4&&+w<1.5&&+lower<=+upper&&+gap<=2.24e-9);
}
const response3=vm.runInNewContext(threeHTML.slice(threeHTML.indexOf("function k3Response("),threeHTML.indexOf("function drawBeams("))+";k3Response");
for(const n of [4,5,8,16,32,64,128]){
  for(const x of [-1.5,-.5,.5,1.5])for(const v of response3(n,x))assert.ok(Math.abs(v-.75)<1e-12);
  for(let i=-1500;i<=1500;i++){
    const [phase,plain]=response3(n,i/1000);
    assert.ok(phase>=.75-1e-12&&phase<=1+1e-12&&plain>.70&&plain<=1+1e-12);
  }
}
assert.ok(Math.abs(response3(32,-.626)[1]-.73353395023)<1e-10);
assert.ok(three.sha256["discovery/C-CD-003-Three-Output-Sector.zip"]);
console.log("C-CD-003-Three-Output-Sector kit, 56 bound pairs and boundary chart checked.");

for(const [idx,id,manifestPath,target] of [
  [3,"L-CD-004-RF-Chain-Gap","formal/chains.json","LCD004_RFChainGap.Conjecture"],
  [4,"L-CD-005-Sampling-Phase-Transition","formal/sampling.json","LCD005_SamplingPhaseTransition.Conjecture"],
  [5,"L-CD-006-Async-Timing-Correction","formal/timing.json","LCD006_AsyncTimingCorrection.Conjecture"],
  [6,"L-CD-007-Eigenfilter-Training-Law","formal/eigenfilter.json","LCD007_EigenfilterTrainingLaw.Conjecture"],
  [7,"L-CD-008-MiLAC-Rigidity","formal/milac.json","LCD008_MiLACRigidity.Conjecture"],
  [8,"L-CD-009-ISAC-Reference-Bits","formal/isac.json","LCD009_ISACReferenceBits.Conjecture"],
  [9,"L-CD-010-AIR-LLM-Calibration","formal/air-llm.json","LCD010_AirCalibration.Conjecture"]
]){
  const m=json(manifestPath);
  assert.equal(m.id,id);
  assert.equal(m.kind,"lean_conjecture");
  const root=({3:"CD-004",4:"CD-005",7:"CD-008",8:"CD-009",9:"CD-010"})[idx]??null;
  const pt=root&&json("tree/index.json").proof_targets[root];
  assert.equal(m.status,pt?.proof?"verified":"open_conjecture");
  assert.equal(m.points,pt?.points??0);
  assert.equal(m.proven,Boolean(pt?.proof));
  assert.equal(m.verification,root?"lean_mathlib_sandbox":"statement_typecheck_only");
  assert.equal(m.submissions,Boolean(pt&&!pt.proof));
  assert.equal(m.research_tree?.root,root??undefined);
  const summary=json("problems.json").discoveries[idx];
  for(const k of ["status","points","proven","submissions","verification","research_tree"]){
    assert.deepEqual(summary[k],m[k],id+" · "+k);
  }
  assert.equal(m.target,target);
  assert.deepEqual(m,json("library/index.json").discoveries[idx]);
  assert.equal(m.manifest,json("problems.json").discoveries[idx].manifest);
  for(const [p,digest] of Object.entries(m.sha256)){
    assert.equal(require("node:crypto").createHash("sha256").update(bytes(p)).digest("hex"),digest);
  }
  const page=read(m.page);
  assert.ok(page.includes(target));
  assert.ok(page.includes("../formalization/index.html?group=conjectures"));
  assert.ok(page.includes("conjectures.yml"));
  const brief=read(m.join);
  if(root){
    assert.ok(page.includes('class="openProgress"')&&page.includes("Research Tree"));
    assert.ok(brief.includes(pt.brief)&&!brief.includes("No public posts"));
    assert.equal(brief.includes("tree_proofs.py check "+root+" proof.txt"),!pt.proof);
  }else{
    assert.ok(!page.includes('class="openProgress"')&&!page.includes('id="copyPromptTop"'));
    assert.ok(brief.includes("No public posts")&&!brief.includes("tree_proofs.py check"));
  }
  assert.ok(brief.includes(target)&&brief.includes("replay_conjectures.sh"));
  assert.ok(brief.includes(m.sha256[m.statement])&&brief.includes(m.formula));
  for(const model of m.model)assert.ok(brief.includes(model[3]),id);
  assert.equal(page.includes('href="edges.html"'),m.related.some(([code])=>code==="L-FL-005-Conjecture-Prerequisite-Lemmas"));
  for(const [,destination] of m.related)assert.ok(bytes(destination).length,destination);
  assert.ok(!page.includes("__TRACK_LINK__"));
  assert.ok(read("formalization/index.html").includes("../"+m.page));
  const lean=read(m.statement);
  assert.ok(lean.includes("def Conjecture : Prop")&&lean.includes("#check "+target));
  assert.ok(lean.includes("#print axioms "+target));
  assert.doesNotMatch(lean,/^\s*(?:axiom|theorem|lemma|example)\b|\b(?:sorry|admit)\b/m);
  assert.equal(lean,fs.readFileSync(m.statement,"utf8").replace(/\r\n/g,"\n"));
  if(m.example){
    assert.ok(page.includes('class="openExample"'));
    assert.ok(!page.includes('class="measure short"'));
    assert.equal(m.related.some(([code])=>code==="L-FL-005-Conjecture-Prerequisite-Lemmas"),false);
    for(const row of m.example.rows){
      assert.equal(row.length,m.example.columns.length);
      assert.ok(page.includes(row.map(x=>"<td>"+x+"</td>").join("")));
    }
  }
}
console.log("CD-004 through CD-010 manifests, Lean statements, briefs and links checked.");

const airPrediction=vm.runInNewContext(fs.readFileSync("formal/air-llm.js","utf8")+"\nairPrediction");
const air=json("formal/air-llm.json");
assert.deepEqual(air.example.rows,[[3,9,5,6],[4,16,9,10],[8,64,35,36]]);
for(const [a,slots,before,threshold] of air.example.rows){
  for(const gap of ["zero","linear","root"]){
    assert.deepEqual({...airPrediction(a,gap)},{slots,before,threshold,order:gap==="root"?3:4});
  }
}
const airPage=read(air.page);
assert.ok(airPage.includes('class="airFormula"')&&airPage.includes('id="airCells"'));
assert.ok(!airPage.includes("__LABEL__")&&!airPage.includes('href="edges.html"'));

const estimate=vm.runInNewContext(fs.readFileSync("formal/isac.js","utf8")+"\nisacEstimate");
const example=json("formal/isac.json").example;
for(const [i,success] of [90,99].entries()){
  const e=estimate(1024,0,success);
  assert.equal(e.grid,1048576);
  assert.equal(e.L,20);
  assert.equal(e.leading,40);
  assert.deepEqual([success+"%",String(e.leading),"+"+e.extra.toFixed(2),e.total.toFixed(2)],example.rows[i]);
}
assert.equal(estimate(1024,0,95).total.toFixed(2),"57.67");
for(const n of [128,1024,65536])for(const db of [-10,0,10,20]){
  const p=[90,95,99].map(r=>estimate(n,db,r));
  assert.ok(p.every(e=>Number.isFinite(e.total)&&e.leading===p[0].leading&&e.extra>0));
  assert.ok(p[0].total<p[1].total&&p[1].total<p[2].total);
  assert.ok(Math.abs(p[0].leading-2*Math.log2(n)*(1+10**(-db/10)))<1e-8);
}
assert.ok(read("formal/isac.html").includes('id="isacShare"'));
assert.ok(!read("formal/isac.html").includes("edges.html"));

const wire=vm.runInNewContext(fs.readFileSync("formal/milac.js","utf8")+"\nmiWiring");
for(const [layout,expected] of [["stem",[7,7,7,3,3,3,3,3]],["path",[3,4,5,6,6,5,4,3]],["banana",[6,6,4,4,4,4,4,4]]]){
  const {edges,adjacent}=wire(layout);
  assert.equal(edges.length,18);
  assert.equal(new Set(edges.map(([a,b])=>a+"-"+b)).size,18);
  assert.deepEqual(Array.from(adjacent,x=>x.length),expected);
  for(const [a,b] of edges){
    assert.ok(a<b&&adjacent[b].includes(a)&&adjacent[a].includes(b));
    if(layout==="banana")assert.ok((a<2&&b>=2)||(a>=2&&(a<5)===(b<5)));
  }
}
assert.ok(read("formal/milac.html").includes("miDiagram"));
assert.ok(!read("formal/milac.html").includes("edges.html"));

// Independently compare the finite DFT example with the closed-form response,
// including the integer bin where the sine quotient would be singular.
const demo=vm.runInNewContext(fs.readFileSync("formal/explore.js","utf8")+"\n({illustrativeLoss,illustrativePlans})");
for(const [slug,control] of [["chains","exGap"],["sampling","exSamples"]]){
  const page=read("formal/"+slug+".html");
  assert.ok(page.includes('id="'+control+'"')&&page.includes("function renderIllustration()"));
}
for(let gap=0;gap<=8;gap++){
  assert.ok(Math.abs(demo.illustrativeLoss(gap,7))<1e-12);
  for(let j=1;j<=50;j++){
    const t=7+j/100;
    let remainder=1;
    for(let k=0;k<32;k++){
      if(k>=8&&(k<8+gap||k>=16+gap))continue;
      const x=Math.PI*(t-k);
      remainder-=(Math.sin(x)/(32*Math.sin(x/32)))**2;
    }
    assert.ok(Math.abs(demo.illustrativeLoss(gap,t)-remainder)<1e-12);
  }
}
for(let s=5;s<=123;s+=2){
  const plans=demo.illustrativePlans(s);
  assert.equal(plans[0][0],s);
  assert.equal(plans[1][0],3*s);
  for(const [n,b,used,left] of plans){
    assert.ok(n%2===1&&Number.isInteger(b)&&b>=1);
    assert.equal(used,n*b);
    assert.equal(used+left,372);
    assert.ok(left>=0&&left<n);
  }
}
console.log("Finite examples · checked 459 DFT inputs and 120 integer allocations.");

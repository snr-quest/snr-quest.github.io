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
for(const p of ["index.html","audits/airy.html","library/index.html","formal/focusing.html"]){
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
console.log("CD-001 dependencies, artifacts and all 20 comparison cases verified.");

const sector=json("discovery/sector.json"),sectorHTML=read(sector.page);
assert.deepEqual(sector,json("library/index.json").discoveries[1]);
assert.equal(sector.points,0);
assert.equal(sector.formal,false);
assert.equal(sector.finite_checks.length,63);
assert.ok(read("index.html").includes(sector.page));
assert.ok(read("discovery/index.html").includes("sector.html"));
assert.ok(read("library/index.html").includes('id="CD-002"'));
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
console.log("CD-002 artifacts and two-channel responses checked.");

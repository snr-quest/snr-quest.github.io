"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs");
const read=f=>fs.readFileSync("_site/"+f,"utf8");
const data=JSON.parse(read("workshop.json"));
const catalog=JSON.parse(read("problems.json"));
assert.equal(catalog.workshop,"workshop.json");
assert.equal(data.projects.length,JSON.parse(read(catalog.roadmap)).projects.length);
const html=read("workshop/index.html");
const embedded=JSON.parse(html.match(/<script>const DATA=(.*?);<\/script>/)[1]);
for(const k of Object.keys(data))assert.deepEqual(data[k],embedded[k]);
for(const p of data.projects){
  const page=read(p.page);
  for(const target of ["queue","suggest"])assert.ok(page.includes("workshop/index.html?target="+p.id+"#"+target));
}
assert.ok(!read("account/index.html").includes("askReviewer"));
assert.ok(!embedded.permissions.researcher.includes("propose"));
assert.deepEqual(Object.keys(embedded.permissions).sort(),["maintainer","planner","researcher","visitor"]);
for(const key of ["review","propose"])assert.ok(embedded.permissions.planner.includes(key));
for(const key of ["decide_role","publish"])assert.ok(!embedded.permissions.planner.includes(key));
assert.ok(!html.includes("inviteRole"));
assert.ok(embedded.invites.every(r=>r.role==="planner"));
assert.ok(embedded.permissions.maintainer.includes("publish"));
for(const r of data.threads){
  const authors=new Set([r.suggestion?.owner_id]);
  for(const v of r.versions){
    authors.add(v.owner_id);
    assert.match(v.digest,/^[0-9a-f]{64}$/);
    assert.ok(v.reviews.every(x=>!authors.has(x.owner_id)));
    if(v.publication){
      assert.ok(v.reviews.length);
      assert.ok(!authors.has(v.publication.owner_id));
      assert.ok(v.reviews.every(x=>x.decision==="approve"&&x.owner_id!==v.publication.owner_id));
    }
  }
}
console.log("Workshop routes, roles and version credits checked");

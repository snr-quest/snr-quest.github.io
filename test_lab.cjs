"use strict";
const assert = require("node:assert/strict");
const {evaluatePilots, parsePilots, validateFile}=require("./metrics.js");
const start=require("./start64.json");
const pilots=start.pilots;
assert.deepEqual(parsePilots("−26，-15，1,4,6,10,19,26"),pilots);
assert.deepEqual(validateFile(JSON.stringify(start)),pilots);
for(const text of ["", "0 1 2 3 4 5 6 7", "1 2 3 4 5 6 7 7", "27 1 2 3 4 5 6 7", "1 2 3 4 5 6 7 8.0"]){
  assert.equal(parsePilots(text),null);
}
for(const text of ['{"task":"pilot64-v1","pilots":[1,2,3,4,5,6,7,8.0]}',
  '{"task":"pilot64-v1","task":"pilot64-v1","pilots":[1,2,3,4,5,6,7,8]}',
  JSON.stringify({...start,score:0}),JSON.stringify({...start,task:"pilot32-v1"})]){
  assert.equal(validateFile(text),null);
}
const base=evaluatePilots(pilots);
assert.equal(base.worst,.5411482162);
assert.equal(base.full,.3816839984);
assert.deepEqual(base.lost,[-26]);
const example=evaluatePilots([-26,-15,1,4,10,19,23,26]);
assert.equal(example.worst,.5331380971);
assert.equal(example.full,.3816425750);
assert.deepEqual(example.lost,[26]);
assert.equal(example.cases.length,8);
console.log("Local scoring and import checks passed");

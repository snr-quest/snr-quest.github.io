"use strict";
const assert=require("node:assert/strict");
const {scoreResearch,keyOf,parseResearch,readValues}=require("./checks.js");
const a=require("./problems/array27-v1/reference.json");
const example=require("./problems/array27-v1/practice.json");
const s=require("./problems/labs451-v1/reference.json");
const w=require("./problems/del16-v1/reference.json");
for(const [input,key,expected] of [[a,"marks",251],[s,"sequence",12625],[w,"words",226]]){
  const v=input[key],raw=JSON.stringify(input);
  assert.deepEqual(parseResearch(raw,input.task,key),v);
  assert.deepEqual(readValues(key,String(v)),v);
  assert.equal(scoreResearch[key](v).value,expected);
  assert.ok(scoreResearch[key](v).valid);
  for(const bad of [raw.replace(input.task,"wrong"),raw.replace("{",'{"task":"foo",'),
      raw+" ".repeat(4096),JSON.stringify({...input,score:100}),"nope"]){
    assert.equal(parseResearch(bad,input.task,key),null);
  }
}
assert.equal(parseResearch('{"task":"del16-v1","words":[1.0]}',w.task,"words"),null);
assert.equal(readValues("marks","1 2"),null);
assert.equal(readValues("sequence","0".repeat(450)),null);
assert.equal(readValues("words","7,7"),null);
assert.deepEqual(scoreResearch.marks(example.marks).holes,[45,203]);
assert.equal(keyOf("marks",a.marks),keyOf("marks",a.marks.map(v=>251-v).reverse()));
const seq=scoreResearch.sequence(s.sequence);
assert.equal(seq.peak,21);
assert.equal(seq.merit.toFixed(8),"8.05548515");
assert.equal(scoreResearch.sequence("0"+s.sequence.slice(1)).value,14293);
assert.equal(keyOf("sequence",s.sequence),keyOf("sequence",Array.from(s.sequence,(c,i)=>+c^(i&1)).reverse().join("")));
assert.equal(scoreResearch.words(w.words).outputs,6410);
assert.deepEqual(scoreResearch.words([0,1]).conflict,{a:0,b:1,out:"0".repeat(14)});
assert.equal(keyOf("words",w.words),keyOf("words",w.words.map(v=>65535-v)));
const alt=w.words.map(v=>v===584?1096:v).sort((a,b)=>a-b);
assert.notEqual(keyOf("words",alt),keyOf("words",w.words));
assert.ok(scoreResearch.words(alt).valid);
console.log("All three research scorers, symmetry and import checks passed");

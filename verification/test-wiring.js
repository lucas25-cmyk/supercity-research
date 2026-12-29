// Node.js 18+. Execute the calculation code of the offline demo in isolation.
const {readFileSync}=require('fs'),vm=require('vm'),assert=require('assert/strict');
const html=readFileSync(__dirname+'/Wiring.html','utf8');
const code=html.split('<script>')[1].split('const el=id')[0],ctx={};
vm.runInNewContext(code+'this.allTrees=records;',ctx,{timeout:3000});
const audit=JSON.parse(readFileSync(__dirname+'/audit.json','utf8'));
const K=audit.census.find(x=>x.n===28).masks;
assert.deepEqual(JSON.parse(JSON.stringify(ctx.allTrees.map(t=>t[0]))),K);
const weights=[1000,...Array(27).fill(1)],plan=ctx.choice(weights);
assert.equal(plan.cost,9);assert.equal(plan.restricted,1008);
let count=0;
for(const t of ctx.allTrees){
 let depth=0;
 function run(S){
  const {log,result}=ctx.replay(t,S);
  assert.deepEqual([...result],S.length?[Math.min(...S),Math.max(...S)]:[]);
  assert(log.length<=9);
  depth=Math.max(depth,log.length);
  for(const {group} of log.slice(1))assert((group[0]===1||group.at(-1)===28)&&group.length===group.at(-1)-group[0]+1);
  count++;
 }
 run([]);
 for(let i=1;i<=28;i++)for(let j=i;j<=28;j++){
   const p=t[0].find(x=>i<=x&&x<=j);
   if(p)run([i,p,j]);
   if(!t[0].includes(i)&&!t[0].includes(j))run([i,j])
 }
 assert.equal(depth,9)
}
console.log('PASS every feasible pair/first-answer state, including empty, across all 24 designs.',count,'cases.');
const robust=ctx.choice(weights,true);
assert.equal(robust.eligible,6);assert.equal(robust.cost,1008);
let more=0;
for(const row of ctx.allTrees.filter(t=>t[3])){
 const T=[row[0],row[3],row[2]];
 function go(S,flag){
  const {log,result}=ctx.replay(T,S,flag);
  assert.deepEqual([...result],S.length?[Math.min(...S),Math.max(...S)]:[]);
  assert(log.length<=9);more++;
 }
 go([],false);
 for(let i=1;i<=28;i++)for(let j=i;j<=28;j++){
   const p=row[0].find(x=>i<=x&&x<=j);
   if(p)go([i,p,j],false);
   if(!row[0].includes(i)&&!row[0].includes(j))go([i,j],false);
 }
 go([10,11],true);
 assert(ctx.replay(T,[10,11],true).log[0].fault)
}
console.log('PASS exact cost jump and all guarded paths',more);

'use strict';
const fs=require('fs'),vm=require('vm'),assert=require('assert');
const html=fs.readFileSync(__dirname+'/Reserve.html','utf8'),src=html.match(/<script>([\s\S]*?)<\/script>/)[1];
const el={};function field(){return {value:'',textContent:'',nodes:[],replaceChildren(){this.nodes=[]},append(x){this.nodes.push(x)}}}
const document={getElementById(id){return el[id]??=field()},createElement:field};
document.getElementById('size').value='112';
const {banks,solve,failure}=vm.runInNewContext(src+'\n;({banks,solve,failure})',{document});
let checked=0;
for(const key in banks){
 const n=+key,[k,b,num,C]=banks[n],budget=n<100?11:13;
 el.size.value=key;el.size.onchange();assert.equal(el.cells.nodes.length,n);
 el.bad.onclick();assert.equal(el.result.textContent,'No layout meets the deadline.');
 el.safe.onclick();assert(el.trace.nodes.length>0);el.active.value='';el.active.oninput();assert.equal(el.result.textContent,'Empty bank');
 el.first.onclick();assert(el.trace.nodes.length<=budget);el.second.onclick();assert(el.trace.nodes.length<=budget);
 el.clear.onclick();assert.equal(el.disabled.value,'');
 const D=new Set(failure(n,b));
 const test=S=>{
   const a=solve(n,D,S);
   assert.equal(a.P.length,k);assert(!a.P.some(i=>D.has(i)));
   assert(a.trace.length<=budget);
   assert.equal(a.pair.join(','),S.size?[Math.min(...S),Math.max(...S)].join(','):'');checked++;
 };
 test(new Set());
 for(let i=1;i<=n;i++)for(let j=i;j<=n;j++)test(new Set([i,j]));
 for(let d=0;d<50;d++)test(new Set(C.filter(i=>(i*61+d*49)%113<30)));
}
console.log('PASS 7 bank sizes, controls and '+checked+' simulated paths including empty banks.');

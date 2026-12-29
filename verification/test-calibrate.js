'use strict';
const fs=require('fs'),vm=require('vm'),assert=require('assert');
const html=fs.readFileSync(__dirname+'/Calibrate.html','utf8'),src=html.match(/<script id="engine">([\s\S]*?)<\/script>/)[1];
const {A,B,star,parse,run,build}=vm.runInNewContext(src+'\n;({A,B,star,parse,run,build})');
assert.strictEqual(build(parse(star),true).yes,null);
assert.throws(()=>parse('8,7'));assert.throws(()=>parse('9,9 8,10 3,4 2,2 10,11'));
let n=0;
for(const s of ['',star,'29,0 9,9 8,10 10,12','1,1 2,5 13,14 15,16','9,9 8,10 8,9']){
 const c=build(parse(s));assert(c.yes&&c.no);assert.strictEqual(c.P,s===star?A:B);
 function check(v,b=false){assert(run(c,new Set(v),b));n++}
 check([]);
 for(let i=1;i<=28;i++)for(let j=i;j<=28;j++){
   check([i,j]);
   const p=c.P.find(k=>i<k&&k<j);if(p)check([i,p,j]);
 }
 for(const k of c.F){const [i,j]=k.split(',').map(Number);check(j?[i,j]:[],true)}
}
const items={};function elt(){return {checked:false,value:'',children:[],append(b){this.children.push(b)},setAttribute(){},replaceChildren(){this.children=[]},insertRow(){const r={insertCell:()=>({})};this.children.push(r);return r}}}
const document={getElementById:id=>items[id]??=elt(),createElement:elt};
document.getElementById('inject').checked=true;document.getElementById('faults').value=star;
vm.runInNewContext(src+'\n'+html.split('</script><script>')[1].split('</script>')[0],{document});
assert.match(items.answer.textContent,/First 9 · Last 9/);assert.match(items.note.textContent,/Injected/);
items.force.checked=true;items.force.onchange();assert.equal(items.log.children.length,0);
items.clean.onclick();items.site322.onclick();assert.match(items.answer.textContent,/First 6 · Last 9/);
items.site415.onclick();assert.match(items.answer.textContent,/First 7 · Last 22/);
items.empty.onclick();assert.match(items.answer.textContent,/Empty/);
console.log('PASS',n,'paths, forced failure, exceptional swap, empty output and both public examples.');

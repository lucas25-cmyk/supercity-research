// Run the offline page with a minimal local DOM and check all controls.
const fs=require('node:fs'), vm=require('node:vm'), assert=require('node:assert/strict');
const data=fs.readFileSync(__dirname+'/TwoBits.html','utf8');
const dom={};
for(const [,i,v] of data.matchAll(/ id="(\w+)"(?: value="([^"]*)")?/g))dom[i]={value:v??''};
const scope={document:{getElementById:i=>dom[i]}};
vm.runInNewContext(data.split('<script>')[1].split('</script>')[0],scope,{timeout:15000});
function call(a,b){return scope.run(a,b)}
for(const [k,bit] of [['miss','Miss'],['hit','Hit']]){
 dom[k].onclick();
 assert(dom.view.innerHTML.includes('<b>'+bit+'</b>'));
 assert(dom.view.innerHTML.includes('81 · 104'));
}
dom.limit.onclick();assert.match(dom.error.textContent,/All four/);
dom.empty.onclick();assert.match(dom.view.innerHTML,/Empty/);
for(const [w,F] of [[],[81,83],[81,82,83],[81,82,83,89,91]].entries()){
 let z=call(F,F);
 assert.equal(z.w,w);assert(z.trace.length<=13);
 assert.deepEqual([...z.answer],w?[Math.min(...F),Math.max(...F)]:[]);
}
console.log("PASS four example buttons and all four messages")

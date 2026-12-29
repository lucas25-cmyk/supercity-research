'use strict'
const fs=require('fs'),vm=require('vm'),assert=require('assert')
const html=fs.readFileSync(__dirname+'/Advice.html','utf8')
const code=html.match(/<script>([\s\S]*?)<\/script>/)[1]
const map={};const document={getElementById(id){return map[id]??={value:'',innerHTML:'',textContent:''}}}
const {trial,C}=vm.runInNewContext(code+'\n;({trial,C})',{document})
for(const i of ['reset','hit','empty','snowA','snowB']){
  map[i].onclick();assert.equal(map.plans.innerHTML.match(/<article>/g).length,3)
}
map.off.value='14';map.off.oninput();assert(!map.plans.innerHTML)
let cnt=0
for(const D of [new Set(),new Set([1,2,3,4,110,111]),new Set([3,7,83,107,108]),new Set(C.slice(-6)),new Set([96,97,81,82]),new Set([96,97,81,82,1]),new Set([96,97,81,82,1,4]),new Set([96,97])]){
 for(let j=0;j<=112;j++)for(let i=1;i<=Math.max(1,j);i++){
  const S=j?new Set([i,j]):new Set()
  for(const d of [13,14,15]){
    const a=trial(D,S,d)
    assert.equal(a.pair.join(','),j?[i,j].join(','):'');assert(a.lines.length<=d)
    assert(a.w>=0&&a.w<(d===13?4496388:d===14?5:1))
    cnt++
  }
 }
}
console.log('PASS '+cnt+' offline simulations and five presets.')

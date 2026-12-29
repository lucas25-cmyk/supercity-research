// Run with Node.js 18+ alongside Sensor.html
const {readFileSync}=require('fs'),vm=require('vm'),assert=require('assert/strict');
const html=readFileSync(__dirname+'/Sensor.html','utf8');
const code=html.split('<script>')[1].split('</script>')[0];
const make=()=>({children:[],setAttribute(k,v){this[k]=v},append(b){this.children.push(b)},replaceChildren(...kids){this.children=kids},click(){if(!this.disabled)this.onclick()}});
const nodes={},el=id=>nodes[id]??=make(),ctx={document:{getElementById:el,createElement:make}};
vm.runInNewContext(code,ctx,{timeout:3000});
function check(n,s){
 const {log,result}=ctx.replay(n,s);
 assert.deepEqual([...result],s.length?[Math.min(...s),Math.max(...s)]:[]);
 assert(log.length<=2*Math.log2(n/14)+7);
 log.forEach(({p,q,yes},i)=>{
  assert(p>=0&&q>=0&&p+q<=n&&p+q>0);
  assert.equal(!!(p*q),i===0);
  assert.equal(yes,s.some(x=>x<=p||x>=n+1-q));
 });
 return log.length
}
for(let j=0;j<16384;j++)check(14,Array.from({length:14},(_,i)=>i+1).filter(i=>j&(1<<(i-1))));
for(const n of [14,28,56,112]){
 let m=check(n,[]);
 for(let x=1;x<=n;x++)for(let y=x;y<=n;y++)m=Math.max(m,check(n,[x,y]));
 assert.equal(m,2*Math.log2(n/14)+7);
 el('size').value=n;el('size').onchange();assert.equal(el('bank').children.length,n);
 el('next').click();assert.equal(el('trace').children.length,1);
 el('back').click();assert.equal(el('trace').children.length,0);
 el('all').click();assert(el('question').textContent.includes('endpoints'));
 el('clear').click();el('all').click();assert(el('question').textContent.includes('No alarms'));
 el('bank').children[n-1].click();el('all').click();assert(el('question').textContent.includes('Only sensor '+n+' '));
 el('reset').click();assert(!el('next').disabled);el('random').click();el('all').click();assert(el('next').disabled);
 console.log('PASS modelled controls, empty set and every pair',n,'maximum depth',m)
}

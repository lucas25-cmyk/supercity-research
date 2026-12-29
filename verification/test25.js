// Evaluate the exact script embedded by build25.py, with a small offline DOM.
const fs=require('fs'),vm=require('vm'),assert=require('assert');
const nodes={};function getElementById(id){return nodes[id]??={value:''}}
const s=fs.readFileSync(__dirname+'/Bank25.html','utf8').split('<script>')[1].split('</script>')[0]
const b={document:{getElementById},Set};vm.createContext(b);vm.runInContext(s+';this.bank=C;this.fixed=S;this.forbidden=H',b)
for(const [id,ans] of [['miss','Endpoints 14 and 106 · 14 readings · report 2'],['hit','Endpoints 14 and 106 · 13 readings · report 2'],['hidden','Endpoints 91 and 92'],['empty','No active sites']]){
 nodes[id].onclick();assert(!nodes.out.hidden&&nodes.answer.textContent.startsWith(ans))
}
nodes.fault.value='16';b.run();assert(nodes.out.hidden)
let n=0,m=0;
function test(f,k){
 const w=b.encode(f);assert(w>=0&&w<5);n++;
 for(const e of b.fixed[w])assert(!f.has(e));
 for(const [u,v] of b.forbidden[w])assert(!(f.has(u)&&f.has(v)))
 if(f.size<6)for(let i=k;i<b.bank.length;i++){f.add(b.bank[i]);test(f,i+1);f.delete(b.bank[i])}
}
test(new Set(),0);assert.equal(n,245506)
for(let w=0;w<5;w++)for(const hit of [0,1])for(let i=0;i<=112;i++)for(let j=i;j<=(i?112:0);j++){
 const e=i?[i,j]:[];
 if(hit?!b.bank.some(v=>v>=i&&v<=j):(b.fixed[w].some(v=>e.includes(v))||b.forbidden[w].some(([x,y])=>e.includes(x)&&e.includes(y))))continue;
 const [ans,d]=b.read(w,hit,(a,z)=>{assert(a>=1&&z<=112&&a<=z&&(a===1||z===112));return e.some(v=>v>=a&&v<=z)});
 assert(d<=14&&ans.join()===e.join());m++
}
assert.equal(m,47834);console.log('PASS four examples, invalid input,',n,'failure sets and',m,'reader cases')


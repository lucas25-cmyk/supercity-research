"""Compile each verified winning first set into an offline cost calculator."""
import json,sys
from pathlib import Path
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p))
from optimize import circuit,axis,states
masks=json.loads((p/'audit.json').read_text())['census'][1]['masks']
def compact(x):
    if x[0]=='leaf':
        return 0 if not x[1] or x[1][1]==0 else 100*x[1][0]+x[1][1]
    return [x[1] if x[0]=='prefix' else -x[1],compact(x[2]),compact(x[3])]
records=[]
for K in masks:
    _,_,u,v=circuit(28,8,K)
    H,_=states(28,K)
    guarded=axis(sorted(set(H)|{(10,11)}),8)
    records.append([K,compact(u),compact(v),compact(guarded) if guarded else None])
assert sum(1 for r in records if r[3])==6
s=(p/'Sensor.html').read_text().split('<main>')[0].replace('Endpoint search','First-test designer')
s+="""
<style>.weights{display:grid;grid-template-columns:repeat(14,1fr);gap:5px;margin:12px 0 16px}.weights label{font:12px ui-monospace,monospace;text-align:center;color:#49695c}
.weights input{width:100%;display:block;text-align:center;border:1px solid #b0cabe;padding:8px 0;border-radius:6px;background:#f5f9f4;font:600 14px system-ui;color:#173f31}
.weights label.wired input{background:#175d54;color:white}details{margin:0 0 15px}.stats{margin-bottom:20px}section+section{margin-top:14px}h2{font:26px Georgia;margin:0}
@media(max-width:780px){.weights{grid-template-columns:repeat(7,1fr)}}.hot{color:#a74718}#bank{margin:16px 0 14px}
</style>
<main>
<header><span>Supercity &nbsp; / &nbsp; Applied mathematics</span><span>28 sensors &nbsp; · &nbsp; 9 rounds</span></header>
<h1>Which nine contacts cost least?</h1>
<p>Price the connections to a single OR gate. The calculator chooses the cheapest of all 24 optimal-size layouts. The gate reports one bit. Later tests can still read every sensor, including those left off the gate.</p>
<section>
<div class="row"><h2>1. Set initial contact costs</h2><div class="group"><button id="example">Expensive first</button><button id="equal">Equal costs</button><button id="mix">Mixed costs</button></div></div>
<p>Enter a whole number from 0 to 9999 per site. Green boxes mark the chosen connections.</p>
<div style="padding:10px 0"><label><input type="checkbox" id="guard"> Allow a false first hit for endpoints 10 and 11</label>
<p style="font-size:14px;margin:5px 0">Try this with Expensive first. The example switches on sites 10 and 11 and injects the false hit. Later scans remain accurate.</p></div>
<div class="weights" id="weights"></div>
<div class="stats"><div><small>Lowest cost</small><b id="cost"></b></div><div><small>End unions only</small><b id="ends"></b></div><div><small>Cost saved</small><b id="saved"></b></div></div>
<div id="chosen" aria-live="polite"></div>
</section>
<section>
<div class="row"><h2>2. Try a snapshot</h2><div class="group"><button id="demo">Sample</button><button id="clear">Clear</button></div></div>
<div id="bank" aria-label="Choose active sensors"></div>
<div class="key"><span><i class="dot alarm"></i> Active alarm</span><span><i class="outline"></i> Next test</span><span><i class="finish"></i> Final endpoints</span></div>
<div class="panel" aria-live="polite"><div id="step" class="tag"></div><div id="question"></div><div id="answer"></div></div>
<nav><div class="group"><button id="back">Back</button><button id="reset">Restart</button></div><div class="group"><button id="all">Show result</button><button id="next">Ask question →</button></div></nav>
<details id="detail"><summary>View answers</summary><ol id="trace"></ol></details>
</section>
<footer>This simulation uses a fixed snapshot. In fault mode the initial bit can also be positive for endpoints 10 and 11. Both answers are supported. Costs apply only to the first gate. Prices and alarms stay on this device. Edit either to restart. At 28 positions every successful first pool contains a successful nine-contact subset. An end union can be trimmed from its inside edges to nine, so the comparison is also exact for that restriction.</footer>
</main>
<script>
const records="""+json.dumps(records,separators=(',',':'))+""";
const ids=Array.from({length:28},(_,i)=>i+1);
function endUnion(K){
 const a=ids.filter(i=>!K.includes(i));
 return a.at(-1)-a[0]+1===a.length
}
function choice(w,guard=false){
 const eligible=guard?records.filter(t=>t[3]).map(t=>[t[0],t[3],t[2]]):records;
 const cost=T=>T[0].reduce((z,k)=>z+w[k-1],0);
 const T=eligible.reduce((a,b)=>cost(a)<cost(b)?a:b);
 const restricted=Math.min(...eligible.filter(t=>endUnion(t[0])).map(cost));
 return {T,cost:cost(T),restricted,eligible:eligible.length}
}
function replay(T,S,guard=false){
 const log=[];
 function ask(group){const truth=group.some(i=>S.includes(i));const fault=guard&&!log.length&&!truth&&S.length>0&&Math.min(...S)===10&&Math.max(...S)===11;const yes=truth||fault;log.push({group,yes,fault});return yes}
 let z=ask(T[0])?T[1]:T[2];
 while(Array.isArray(z)){const cut=z[0];z=ask(ids.filter(i=>cut>0?i<=cut:i>=-cut))?z[1]:z[2]}
 return {result:z?[Math.floor(z/100),z%100]:[],log}
}
const el=id=>document.getElementById(id);
const boxes=[],buttons=[];
let step=0,S=[7,12,24],length=0;
function words(g){
 let l=0,out=[];
 for(let i=0;i<g.length;i++)if(i===g.length-1||g[i]+1!==g[i+1]){out.push(i===l?String(g[i]):g[l]+'–'+g[i]);l=i+1}
 return out.join(', ')
}
function render(){
 const w=boxes.map(b=>Number(b.value));
 if(boxes.some((b,i)=>b.value.trim()===''||!Number.isInteger(w[i])||w[i]<0||w[i]>9999||!/^[0-9]{1,4}$/.test(b.value))){
   el('chosen').textContent='Use whole numbers from 0 through 9999 in every field.';
   for(let id of ['cost','saved','ends'])el(id).textContent='—';
   el('question').textContent='Waiting for valid costs.';el('answer').textContent='';el('step').textContent='';
   for(let id of ['back','next','all','reset'])el(id).disabled=true;
   el('trace').replaceChildren();buttons.forEach(b=>b.className='sensor');boxes.forEach(b=>b.parentNode.className='');return
 }
 const guard=el('guard').checked;
 const {T,cost,restricted,eligible}=choice(w,guard),{result,log}=replay(T,S,guard);
 length=log.length;
 const done=step>=length,cur=log[step];
 el('cost').textContent=cost;el('saved').textContent=restricted-cost;el('ends').textContent=restricted;
 el('chosen').textContent='Selected sites  ·  '+words(T[0])+'  ·  '+eligible+' feasible layouts';
 boxes.forEach((b,i)=>b.parentNode.className=T[0].includes(i+1)?'wired':'');
 buttons.forEach((b,j)=>{const i=j+1;b.setAttribute('aria-pressed',S.includes(i));
 b.className='sensor'+(done?(result.includes(i)?' endpoint':''):(cur.group.includes(i)?' probe':''))});
 el('step').textContent=done?'Complete · '+step+' responses':'Question '+(step+1)+' of at most 9';
 el('question').textContent=done?(result.length?(result[0]===result[1]?'Only sensor '+result[0]+' is active.':'The endpoints are '+result[0]+' and '+result[1]+'.'):'No alarms are active.'):'Any alarm at '+words(cur.group)+'?';
 el('answer').textContent=log[0].fault && step===1?'The first hit was spurious. The controller only observed yes.':done?'The search used only the responses below.':step?'Last answer was '+(log[step-1].yes?'yes.':'no.'):'The first response covers nine sites.';
 el('trace').replaceChildren(...log.slice(0,step).map(v=>{const li=document.createElement('li');li.textContent=words(v.group)+' → '+(v.yes?'yes':'no')+(v.fault?' (false hit)':'');return li}));
 el('back').disabled=el('reset').disabled=!step;el('all').disabled=el('next').disabled=done
}
function restart(){step=0;render()}
for(let i of ids){
 const l=document.createElement('label'),v=document.createElement('input');
 l.textContent=String(i);v.inputMode='numeric';v.maxLength=4;v.setAttribute('aria-label','Cost at '+i);v.oninput=restart;
 l.append(v);el('weights').append(l);boxes.push(v);
 const b=document.createElement('button');b.textContent=String(i);b.setAttribute('aria-label','Alarm at '+i);
 b.onclick=()=>{S=S.includes(i)?S.filter(k=>k!==i):[...S,i];restart()};
 el('bank').append(b);buttons.push(b)
}
function preset(f){boxes.forEach((b,i)=>b.value=String(f(i)));restart()}
el('guard').onchange=()=>{if(el('guard').checked)S=[10,11];restart()};
el('example').onclick=()=>preset(i=>i===0?1000:1);
el('equal').onclick=()=>preset(()=>1);
el('mix').onclick=()=>preset(i=>1+(17*i*i+43*i+11)%89);
el('clear').onclick=()=>{S=[];restart()};el('demo').onclick=()=>{S=[7,12,24];restart()};
el('next').onclick=()=>{step++;render()};el('back').onclick=()=>{step--;render()};
el('reset').onclick=restart;el('all').onclick=()=>{step=length;render();el('detail').open=true};
el('example').click();
</script></html>"""
(p/'Wiring.html').write_text(s)

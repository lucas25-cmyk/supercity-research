"""Rebuild the offline contact selector using only the verified witnesses."""
import sys,math,json
from pathlib import Path
d=Path(__file__).resolve().parent
sys.path.insert(0,str(d))
from switch import ROWS,templates
from replay57 import observations
series=dict(observations())
out={}
for n,(p,q,k,b) in ROWS.items():
    out[n]=[k,b,math.comb(k+b,k),*templates(n),
            [[i+1 for i in range(1,n) if s[i]>s[i-1]] for s in series.values()]]
html="""<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Contact reserve · Supercity 54</title>
<style>
*{box-sizing:border-box}body{margin:0;background:#f7f6f1;color:#18312e;font:16px/1.55 system-ui,sans-serif}
main{max-width:1090px;margin:auto;padding:32px 23px}header{display:flex;align-items:center;justify-content:space-between;border-bottom:1px solid #bbccc5;padding-bottom:14px;font:650 13px system-ui;letter-spacing:1px}
h1{font:normal clamp(33px,5vw,58px)/1.13 Georgia;margin:25px 0 12px;letter-spacing:-1px}
h2{font:normal 24px Georgia;margin:4px 0 10px}p{margin:10px 0 15px;max-width:78ch}
.bar{display:flex;gap:8px;flex-wrap:wrap;align-items:center;margin:12px 0}
input,button,select{font:inherit;color:inherit;background:white;border:1px solid #a6b9b2;padding:8px 10px;border-radius:5px}button,select{cursor:pointer}
button:hover,button:focus{border-color:#086b5e;background:#e6f2eb}label{display:block;margin-top:14px;font-weight:650}
input{display:block;width:100%;margin-top:5px;font-weight:400}
#cells{display:grid;grid-template-columns:repeat(16,1fr);gap:4px;padding:14px 0}
.site{font:500 13px ui-monospace,monospace;position:relative;padding:10px 0;border:1px solid #ccd4ce;border-radius:4px;text-align:center}
.backup{background:#dceee9;border-color:#6c9d93}.live{background:#09685b;color:white;border-color:#09685b}
.off{background:#f6e1d9;color:#8e3014;text-decoration:line-through;border-color:#d69782}
.alarm:after{position:absolute;content:'';width:7px;height:7px;border-radius:50%;right:2px;top:2px;background:#f8b62d;border:1px solid #69491c}
.deck{display:grid;grid-template-columns:1.25fr 1fr;gap:24px;margin-top:20px}
.panel{background:white;border:1px solid #d5dfd9;border-radius:8px;padding:20px}
#result{font:normal 27px/1.3 Georgia;color:#075a50;margin:10px 0}
#trace{font:14px/1.5 ui-monospace,monospace;padding-left:35px}li{padding:2px 0}
small,footer{color:#49645f;font-size:14px}footer{margin:18px 0}
@media(max-width:700px){.deck{grid-template-columns:1fr}#cells{grid-template-columns:repeat(8,1fr)}main{padding:18px 12px}header{font-size:11px}.panel{padding:14px}}
</style>
<main><header><span>SUPERCITY 54 &nbsp; / &nbsp; LAB 57</span><span>OFFLINE · THEOREM 8</span></header>
<h1>How many contacts can fail?</h1>
<p>The first reading checks a chosen set of sites. Later readings scan from either end. A crossed-out site cannot join the first set, but can still trigger an alarm and be found by a scan.</p>
<div class="bar"><b>Bank size</b><select id="size" aria-label="Bank size">""" + ''.join(f'<option {"selected" if n==112 else ""}>{n}</option>' for n in out)+"""</select>
<button id="safe">Maximum guaranteed loss</button><button id="bad">One more failure</button><button id="clear">Restore contacts</button></div>
<div id="info"></div>
<div id="cells"></div>
<small>Dark green means selected. Pale green means spare. Crossed out means unavailable. A gold dot marks an active site.</small>
<div class="deck"><div class="panel"><h2>Change the snapshot</h2>
<label>Unavailable for the first reading<input id="disabled" inputmode="text"></label>
<label>Active alarms<input id="active" inputmode="text"></label>
<small>Use spaces or commas between site numbers. Clear alarms to test an empty bank.</small>
<div class="bar"><button id="preset">Example</button><button id="first">SNOTEL 322</button><button id="second">SNOTEL 415</button></div>
<small>The historical presets mark increases in daily snow water equivalent from 1 January 2025 in Colorado. Day one is the reference. Source: USDA NRCS Air and Water Database. This is a simulation of a frozen alarm bank.</small></div>
<div class="panel" aria-live="polite"><h2>Recovered endpoints</h2><div id="result"></div><div id="status"></div><ol id="trace"></ol></div></div>
<footer>The firmware uses one fixed inventory per size and selects its first available contacts in numerical order. It stores two tree templates for that inventory. For arbitrary losses beyond the guarantee, another inventory may succeed. The preset obstruction rules out every inventory.</footer>
</main><script>
const banks="""+json.dumps(out,separators=(',',':'))+""";
const seq=n=>Array.from({length:n},(_,j)=>j+1)
function failure(n,t){return [...seq(Math.ceil(t/2)),...seq(Math.floor(t/2)).map(i=>n+1-i)].sort((a,b)=>a-b)}
function solve(n,D,active){
 const [k,b,num,C,yes,no]=banks[n], P=C.filter(i=>!D.has(i)).slice(0,k)
 if(P.length<k)return {P:[],blocked:true,obstruction:failure(n,b+1).every(x=>D.has(x))}
 const T=seq(n).filter(i=>!P.includes(i)),hit=P.some(i=>active.has(i))
 const trace=['Initial set → '+Number(hit)]
 let node=hit?yes:no
 while(node[0]!=='answer'){
   const [tag,r,u,v]=node
   const c=hit?r:T[Math.min(r,T.length)-1], l=tag==='prefix'?1:c, h=tag==='prefix'?c:n
   const bit=seq(h-l+1).some(i=>active.has(i+l-1))
   trace.push('Sites '+l+'–'+h+' → '+Number(bit));node=bit?u:v
 }
 return {P,trace,pair:hit?node[1]:node[1].map(i=>T[i-1])}
}
const elt=id=>document.getElementById(id), size=()=>Number(elt('size').value)
function paint(){
 const n=size(),[k,b,num,C]=banks[n],budget=n<100?11:13
 const parse=id=>new Set(elt(id).value.split(/[ ,]+/).filter(Boolean).map(Number))
 const D=parse('disabled'),A=parse('active')
 elt('info').textContent=C.length+' installed  ·  '+k+' selected  ·  '+b+' guaranteed losses  ·  '+num.toLocaleString('en-US')+' possible selections'
 elt('cells').replaceChildren();elt('trace').replaceChildren();elt('status').textContent=''
 if([...D,...A].some(i=>!Number.isInteger(i)||i<1||i>n)){elt('result').textContent='Use site numbers 1 to '+n+'.';return}
 const x=solve(n,D,A)
 for(const i of seq(n)){
   const cell=document.createElement('span');cell.textContent=i
   cell.className='site '+(D.has(i)?'off':x.P.includes(i)?'live':C.includes(i)?'backup':'')+(A.has(i)?' alarm':'')
   elt('cells').append(cell)
 }
 if(x.blocked){
   elt('result').textContent=x.obstruction?'No layout meets the deadline.':'This inventory cannot run.'
   elt('status').textContent=x.obstruction?'These losses include the certified obstruction.':'Other inventories have not been tested here.';return
 }
 elt('result').textContent=x.pair.length?x.pair.join(' → '):'Empty bank'
 elt('status').textContent=x.trace.length+' of '+budget+' readings used'
 for(const row of x.trace){const li=document.createElement('li');li.textContent=row;elt('trace').append(li)}
}
function setLoss(extra){elt('disabled').value=failure(size(),banks[size()][1]+extra).join(' ');paint()}
function preset(){elt('active').value=[1,Math.floor(size()*.68),size()-2].join(' ');setLoss(0)}
elt('size').onchange=preset;elt('preset').onclick=preset
elt('active').oninput=elt('disabled').oninput=paint
elt('safe').onclick=()=>setLoss(0);elt('bad').onclick=()=>setLoss(1)
elt('clear').onclick=()=>{elt('disabled').value='';paint()}
for(const [idx,id] of ['first','second'].entries())elt(id).onclick=()=>{elt('active').value=banks[size()][6][idx].join(' ');paint()}
preset()
</script></html>"""
(d/'Reserve.html').write_text(html,encoding='utf-8')

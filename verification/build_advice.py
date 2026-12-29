"""Create the offline advice comparison. Rebuild after running the proof checks."""
import json,sys
from pathlib import Path
d=Path(__file__).resolve().parent
sys.path.insert(0,str(d))
from advice import templates,template109,group_tree,groups
from replay57 import observations
C,hit,miss=templates(112)
data=[C,hit,miss,template109(),groups,group_tree(0),group_tree(1)]
history=[[i+1 for i in range(1,112) if w[i]>w[i-1]] for _,w in observations()]
page="""<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Two readings · Supercity 54</title>
<style>
*{box-sizing:border-box}body{margin:0;background:#f5f5ef;color:#142e34;font:16px/1.55 system-ui,sans-serif}
main{max-width:1060px;margin:auto;padding:26px}header{font:650 13px system-ui;letter-spacing:.09em;border-bottom:1px solid #c8d3cd;padding:12px 0}
h1{font:normal clamp(35px,5vw,54px)/1.13 Georgia;margin:26px 0 14px;letter-spacing:-1.2px}
p{max-width:80ch}button,input{font:inherit;background:white;color:inherit;border:1px solid #abbcb9;border-radius:4px;padding:7px 10px}
button{cursor:pointer;margin:8px 4px 8px 0}button:hover{background:#e3f3ea}
input{width:100%;margin:5px 0 2px;font-weight:400}label{font-weight:600;display:block}
.inputs,.plans{display:grid;gap:16px;grid-template-columns:1fr 1fr;margin-top:22px}
.plans{grid-template-columns:repeat(3,1fr);margin-top:14px}
article{background:white;padding:18px;border:1px solid #dfe2db;border-radius:7px;border-top:4px solid #096e67}
article:nth-child(2){border-top-color:#9c6212}article:nth-child(3){border-top-color:#486696}
h2{font:normal 29px Georgia;margin:14px 0 4px}
strong{display:block;font:600 22px system-ui;margin:10px 0 2px}
small,footer{color:#49645f;font-size:14px}footer{margin-top:18px;border-top:1px solid #bbc9c2;padding-top:14px}
summary{cursor:pointer;color:#06635c;font-weight:600;margin:10px 0}
code{display:block;letter-spacing:.025em;color:#173d45;background:#f3f7f4;padding:8px 6px;margin-top:8px;font:14px monospace;white-space:nowrap}
div#note{font-size:15px;font-weight:600;padding:6px 0}
ol{font:14px/1.7 monospace;padding-left:32px}
@media(max-width:800px){.inputs,.plans{grid-template-columns:1fr}main{padding:15px}article{padding:15px}}
</style>
<main><header>SUPERCITY 54 &nbsp; / &nbsp; THEOREM 11 &nbsp; · &nbsp; OFFLINE EXPERIMENT</header>
<h1>What are two extra readings worth?</h1>
<p>In a 112-site bank the first OR gate covers sites 1–9 and 81–112. Up to six connections can fail. The diagnostic unit knows which ones. The reader gets a short message, the gate’s answer and then one bit per end scan.</p>
<div class="inputs"><label>Failed contacts<input id="off" value="1 2 3 4 110 111"></label><label>Active alarms<input id="alarms" value="1 77 110"></label></div>
<small>Separate site numbers with spaces or commas. Failed connections can still be active and appear on end scans.</small>
<div><button id="reset">Hidden endpoints</button><button id="hit">Interior hit</button><button id="empty">Empty</button><button id="snowA">SNOTEL 322</button><button id="snowB">SNOTEL 415</button></div>
<div id="note" role="status"></div><div class="plans" id="plans"></div>
<footer>The 23-bit and zero-bit requirements are exact for their worst-case deadlines. The middle protocol uses five reports. Group A covers sites 96–105 and B covers the other installed sites on the right. The three triples cover sites 1–9. The historical examples mark daily increases in snow water equivalent in the first 112 days of 2025 at two Colorado stations, with day one as the reference. Source: USDA NRCS SNOTEL. Results simulate an ordered register. Wall time, energy and hardware cost are outside this model.</footer>
</main><script>
const [C,H,M,W,G,A,B]="""+json.dumps(data,separators=(',',':'))+""",weather="""+json.dumps(history)+""";
const range=n=>Array.from({length:n},(_,i)=>i+1),bank=range(112)
function bin(n,k){let x=1;if(n<k)return 0;for(let j=1;j<=k;j++)x=x*(n-j+1)/j;return x}
function report(D,d){
 if(d===15)return 0
 if(d===14){
  for(let j=0;j<2;j++)if(G[j].filter(x=>D.has(x)).length<=1)return 3+j
  return [0,1,2].find(i=>C.slice(3*i,3*i+3).every(x=>!D.has(x)))
 }
 const F=[...D,...C.filter(x=>!D.has(x)).slice(0,6-D.size)].sort((a,b)=>a-b)
 return F.reduce((v,x,i)=>v+bin(C.indexOf(x),i+1),0)
}
function reader(d,w,hit,scan){
 if(d===15){
  const [x,y]=[0,1].map(ax=>{let l=0,h=112;while(l<h){let c=Math.floor((l+h)/2)+1;if(ax?scan(113-c,112):scan(1,c))h=c-1;else l=c}return l})
  return x===112?[]:[x+1,112-y]
 }
 let safe
 if(d===13){
  let j=40,miss=[]
  for(let t=6;t>0;t--){while(bin(j,t)>w)j--;miss.push(C[j]);w-=bin(j--,t)}
  safe=C.filter(i=>!miss.includes(i))
 }else safe=w<3?C.slice(3*w,3*w+3):[]
 const T=bank.filter(i=>!safe.includes(i))
 let tree=hit?H:d===13?M:w===3?A:w===4?B:W
 while(tree[0]!=='answer'){
  const [tag,r,u,v]=tree,c=hit?r:T[Math.min(r,T.length)-1]
  tree=(tag==='prefix'?scan(1,c):scan(c,112))?u:v
 }
 return hit?tree[1]:tree[1].map(i=>T[i-1])
}
function trial(D,S,d){
 const w=report(D,d),hit=C.some(i=>!D.has(i)&&S.has(i))
 const lines=['First OR → '+Number(hit)+(d===15?' (ignored)':'')]
 const pair=reader(d,w,hit,(l,r)=>{let bit=false;for(let i=l;i<=r;i++)if(S.has(i)){bit=true;break}lines.push(l+'–'+r+' → '+Number(bit));return bit})
 return {w,pair,lines}
}
const field=i=>document.getElementById(i)
function render(){
 const parse=id=>new Set(field(id).value.split(/[ ,]+/).filter(Boolean).map(Number))
 const D=parse('off'),S=parse('alarms')
 field('plans').innerHTML=''
 if(D.size>6||[...D].some(i=>!C.includes(i))||[...S].some(i=>!bank.includes(i))){field('note').textContent='Use up to six failures in sites 1–9 or 81–112 and alarms anywhere in 1–112.';return}
 field('note').textContent=D.size+' failed connections  ·  '+S.size+' active sites'
 for(let d of [13,14,15]){
  const {w,pair,lines}=trial(D,S,d),b=d===13?23:d===14?3:0
  let html='<article><b>'+d+' readings allowed</b><h2>'+b+' diagnostic bits</h2><small>'+['Rank of a padded failure set',w<3?'Intact triple '+(w+1):'At most one failure in group '+(w===3?'A':'B'),'Two binary searches'][d-13]+'</small><code>'+(b?w.toString(2).padStart(b,'0'):'No message')+'</code><strong>'+(pair.length?pair.join(' → '):'Empty bank')+'</strong><small>'+lines.length+' readings used</small><details><summary>Inspect scans</summary><ol>'+lines.map(z=>'<li>'+z+'</li>').join('')+'</ol></details></article>'
  field('plans').innerHTML+=html
 }
}
field('off').oninput=field('alarms').oninput=render
function preset(v){field('off').value='1 2 3 4 110 111';field('alarms').value=v;render()}
field('reset').onclick=()=>preset('1 77 110')
field('hit').onclick=()=>preset('1 8 77 110')
field('empty').onclick=()=>preset('')
field('snowA').onclick=()=>preset(weather[0].join(' '))
field('snowB').onclick=()=>preset(weather[1].join(' '))
render()
</script></html>"""
(d/'Advice.html').write_text(page,encoding='utf-8')

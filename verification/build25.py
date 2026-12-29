"""Build a self-contained controller demonstration. No runtime network requests."""
import json,sys
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from bank25 import installed,singles,holes,gettree,templates
data=[sorted(installed),[sorted(s) for s in singles],[sorted(g) for g in holes],
      templates(112)[1],[gettree(i) for i in range(5)]]
page=r'''<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>25 contacts · Supercity</title><style>
*{box-sizing:border-box}body{background:#f4f4ef;color:#173131;font:16px/1.5 system-ui,sans-serif;margin:0}
main{max-width:1030px;margin:auto;padding:24px}header{font-size:13px;letter-spacing:.13em;border-bottom:1px solid #bbc9c2;padding:10px 0}
h1{font:normal clamp(30px,5vw,51px)/1.12 Georgia;margin:26px 0 12px}p{max-width:75ch}
input,button{font:inherit;border:1px solid #a5b7b1;padding:8px 12px;border-radius:6px;background:#fff;color:inherit}
button{cursor:pointer}button:hover{border-color:#08735f}button:focus-visible,input:focus-visible{outline:3px solid #738fc5}
label,input{display:block;width:100%}input{margin-top:6px}#run{background:#115951;color:white}
form,.controls,.key{display:flex;gap:12px;flex-wrap:wrap;align-items:end}form{margin:18px 0}
label{flex:1;min-width:215px}.states{display:grid;grid-template-columns:repeat(28,1fr);gap:3px;margin:14px 0}
.states span{text-align:center;border:1px solid transparent;border-radius:3px;background:#e3e7e3;color:#5a6d6b;padding:6px 0;font-size:12px}
.states .wired,.key .wired{background:#b0dbcd;color:#123c34}.states .off,.key .off{background:#973f30;color:white}
.states .alarm,.key .alarm{border:2px solid #203b94;font-weight:bold}
.key {font-size:14px;align-items:center}.key b{padding:2px 6px;border-radius:3px;font-weight:normal}
summary{cursor:pointer}table{border-collapse:collapse;width:100%;margin:14px 0}
th,td{padding:6px 10px;text-align:left;border-bottom:1px solid #d0dbd6;font-variant-numeric:tabular-nums}
#answer{font-weight:650;margin-top:21px;padding:14px 16px;background:#164c43;color:#fff;border-radius:5px}
#err{color:#943221;font-weight:bold}small{font-size:13px} @media(max-width:720px){.states{grid-template-columns:repeat(14,1fr)}main{padding:16px}.states span{font-size:10px}}
</style><main>
<header>SUPERCITY 54 &nbsp; / &nbsp; ENDPOINT SEARCH</header>
<h1>Find the first and last active sites</h1>
<p>Only 25 of the 112 sites are wired into the first reading. Disable up to six of those contacts. A diagnostic unit sends one of five reports using the failure list alone. Later scans read from either end and still work at failed contacts.</p>
<div class="controls"><button id="miss">Gate misses</button><button id="hit">Interior hit</button><button id="hidden">Both ends failed</button><button id="empty">Empty input</button></div>
<form id="form"><label>Failed contacts<input id="fault" value="1, 2, 87, 88, 82, 83"></label>
<label>Active sites<input id="active" value="14, 106"></label><button id="run">Run search</button></form>
<div id="err" role="alert"></div>
<section id="out"><div class="key"><b class="wired">Working contact</b><b class="off">Failed contact</b><b class="alarm">Active site</b><span>Gray sites have no initial contact.</span></div>
<div class="states" id="grid"></div>
<div id="answer" aria-live="polite"></div>
<p id="explain"></p>
<table><thead><tr><th>Reading</th><th>Sites tested</th><th>Any active?</th></tr></thead><tbody id="trace"></tbody></table></section>
<details><summary>What the report means</summary>
<p>For each report, no listed singleton has failed and no listed pair has both contacts failed. A gate miss therefore rules out those singletons as endpoints and those pairs as simultaneous endpoints. Each report has its own search tree for a miss. All reports use the same tree for a hit.</p><div id="lists"></div></details>
<p><small>Simulated exact OR readings. This demonstrates feasibility with five reports. The original 41-contact bank has a different open question about four reports.</small></p>
</main><script>
const [C,S,H,hitTree,missTrees]=DATA25;
function encode(f){return [3,4,0,1,2].find(w=>S[w].every(i=>!f.has(i))&&H[w].every(([i,j])=>!f.has(i)||!f.has(j)))}
function read(w,bit,scan){
 let t=bit?hitTree:missTrees[w],n=1;
 while(t[0]!=="answer"){
   const [kind,k,yes,no]=t;
   t=(kind==="prefix"?scan(1,k):scan(k,112))?yes:no;
   if(++n>14)throw Error("Depth check failed");
 }
 return [t[1],n]
}
function simulate(f,a){
 const w=encode(f),gate=C.some(i=>!f.has(i)&&a.has(i)),trace=[["All working contacts",gate]];
 const [ans,n]=read(w,gate,(l,r)=>{const b=Array.from(a).some(i=>i>=l&&i<=r);trace.push([l+" – "+r,b]);return b});
 return {w,gate,ans,n,trace}
}
const el=id=>document.getElementById(id);
function parse(id){
 const t=el(id).value.trim();if(!t)return new Set();
 let vals=t.split(/[,\s]+/).map(Number);
 if(vals.some(i=>!Number.isInteger(i)||i<1||i>112))throw Error("Enter site numbers from 1 through 112 separated by commas.");
 return new Set(vals)
}
function run(){
 try{
 const f=parse("fault"),a=parse("active");
 if(f.size>6||Array.from(f).some(i=>!C.includes(i)))throw Error("Choose at most six failures among the 25 wired contacts.");
 const {w,gate,ans,n,trace}=simulate(f,a);
 el("err").textContent="";el("out").hidden=false;
 el("grid").innerHTML=Array.from({length:112},(_,k)=>{let i=k+1;return '<span class="'+(f.has(i)?"off":C.includes(i)?"wired":"")+(a.has(i)?" alarm":"")+'">'+i+'</span>'}).join("");
 el("answer").textContent=(ans.length?"Endpoints "+ans.join(" and "):"No active sites")+" · "+n+" readings · report "+w+" ("+w.toString(2).padStart(3,"0")+")";
 el("explain").textContent=gate?"The gate hit. The reader follows the common hit tree.":"The gate missed. The reader uses the miss tree for report "+w+".";
 el("trace").innerHTML=trace.map(([s,t],i)=>"<tr><td>"+(i+1)+"</td><td>"+s+"</td><td>"+(t?"Yes":"No")+"</td></tr>").join("");
 }catch(e){el("err").textContent=e.message;el("out").hidden=true}
}
el("form").onsubmit=e=>{e.preventDefault();run()};
for(const [id,f,a] of [["miss","1,2,87,88,82,83","14,106"],["hit","1,2,87,88,82,83","14,92,106"],["hidden","91,92","91,92"],["empty","",""]]){
 el(id).onclick=()=>{el("fault").value=f;el("active").value=a;run()}
}
el("lists").innerHTML=H.map((h,w)=>"<p><strong>Report "+w+"</strong> &nbsp; "+[...S[w],...h.map(([a,b])=>"("+a+", "+b+")")].join(" · ")+"</p>").join("");
run()
</script></html>'''
(here/'Bank25.html').write_text(page.replace('DATA25',json.dumps(data,separators=(',',':'))),encoding='utf8')


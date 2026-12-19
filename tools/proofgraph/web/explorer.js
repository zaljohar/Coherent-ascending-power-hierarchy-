'use strict';
const $=id=>document.getElementById(id), names=Object.keys(NODES), reverse=new Map();
const edges=n=>[...new Set([...NODES[n].typeDeps,...NODES[n].valueDeps,...NODES[n].extraDeps])];
for(const n of names) for(const d of edges(n)){if(!reverse.has(d))reverse.set(d,[]);reverse.get(d).push(n)}
const parents=new Map([[AUDIT.root,null]]), q=[AUDIT.root];
for(let i=0;i<q.length;i++)for(const d of edges(q[i]))if(!parents.has(d)){parents.set(d,q[i]);q.push(d)}
$('stats').textContent= AUDIT.total.toLocaleString()+' declarations · '+AUDIT.edges.toLocaleString()+' direct references · '+AUDIT.targets.length+' audited endpoints';
function nodeButton(n){const b=document.createElement('button');b.textContent=n;b.onclick=()=>show(n);return b}
function list(id,items,role){const box=$(id);box.replaceChildren();for(const n of items){const li=document.createElement('li');li.append(nodeButton(n));if(role)li.append(document.createTextNode(' · '+role(n)));box.append(li)}if(!items.length)box.textContent='None'}
function show(n){const r=NODES[n];if(!r)return;$('selected').textContent=r.display+' — '+r.kind;
$('source').hidden=!r.source;$('source').href=r.source||'#';$('signature').textContent=r.signature||'External dependency; consult its source for the signature.';
list('uses',edges(n).sort(),d=>['type','proof/value','structure'].filter((a,i)=>r[['typeDeps','valueDeps','extraDeps'][i]].includes(d)).join(', '));
list('usedby',(reverse.get(n)||[]).sort());
const trace=[];if(parents.has(n)){for(let p=n;p!==null;p=parents.get(p))trace.unshift(p);list('trace',trace)}else $('trace').textContent='Not in the final theorem closure; reachable from another audited endpoint.';
}
function search(){const term=$('query').value.toLowerCase().trim(),hits=term?names.filter(n=>n.toLowerCase().includes(term)||NODES[n].display.toLowerCase().includes(term)):AUDIT.targets;
$('matches').replaceChildren();for(const n of hits.slice(0,250)){const o=document.createElement('option');o.value=n;o.textContent=n;$('matches').append(o)}$('count').textContent=hits.length+' matches'+(hits.length>250?' (first 250 shown)':'');}
$('query').addEventListener('input',search);$('matches').addEventListener('change',e=>show(e.target.value));
function diagram(id){
 const svg=new DOMParser().parseFromString(DIAGRAMS[id],"image/svg+xml").documentElement;
 $("diagram").replaceChildren(document.importNode(svg,true));
 for(const group of $("diagram").querySelectorAll("g.node")){
  const name=group.querySelector("title")?.textContent;
  if(!NODES[name])continue;
  group.setAttribute("tabindex","0");group.setAttribute("role","button");
  const select=e=>{e.preventDefault();show(name);$("selected").scrollIntoView({block:"nearest"});};
  group.addEventListener("click",select);
  group.addEventListener("keydown",e=>{if(e.key==="Enter"||e.key===" ")select(e)});
 }
}
for(const id of ['overview','foundations'])$(id).onclick=()=>{for(const k of ['overview','foundations'])$(k).setAttribute('aria-pressed',String(k===id));diagram(id);$('download').href=id+'.svg'};
diagram('overview');search();show(AUDIT.root);

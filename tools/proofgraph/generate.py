#!/usr/bin/env python3
"""Render and audit actual checked Lean declaration references."""
import argparse, collections, gzip, hashlib, json, re, subprocess
from pathlib import Path
from urllib.parse import quote
from xml.etree import ElementTree as ET

HERE = Path(__file__).resolve().parent
ROOT = 'StrictHomogeneity.Marked.Rank.final'
BASE = {'propext', 'Classical.choice', 'Quot.sound'}
FIELDS = ('typeDeps', 'valueDeps', 'extraDeps')
PREFIX = 'StrictHomogeneity.'
LABELS = {
 ROOT: 'Final theorem: relative satisfiability',
 PREFIX+'Marked.Exact.boffa_to_marked_and_NF':'Combined satisfiability theorem',
 PREFIX+'Marked.Exact.boffa_to_marked':'Boffa-ZF → marked hierarchy',
 PREFIX+'Marked.Exact.marked_to_NF':'Marked hierarchy → full NF',
 PREFIX+'Marked.Exact.interpret_model':'Interpretation in every target model',
 PREFIX+'Marked.Exact.interpreted_empty':'Unique interpreted empty set',
 PREFIX+'Marked.Hierarchy.predication':'Pure predication lemma',
 PREFIX+'Marked.Hierarchy.comprehension':'Full stratified comprehension',
 PREFIX+'Marked.singleF_step':'Single coherent external F',
 PREFIX+'Marked.recodes_mem':'Recoding preserves predication',
 PREFIX+'Marked.disjoint':'Pairwise disjoint tiers',
 PREFIX+'WeakBoffa.ascending':'Ordinary coherent powerset tower',
 PREFIX+'Untagged.ZFKit.NatDomain.boffa_not_finite':'Internally infinite seed',
}
STATEMENT = 'Sat(Boffa-ZF) → Sat(CAMPH) ∧ Sat(NF)'
def require(ok, why):
    if not ok: raise ValueError(why)
def deps(row):
    return set().union(*(row[f] for f in FIELDS))
def walk(nodes, root):
    parents = {root: None}
    q = collections.deque([root])
    while q:
        n = q.popleft()
        for d in sorted(deps(nodes[n])):
            if d not in parents:
                parents[d] = n
                q.append(d)
    return parents
def paths(parents, targets):
    edges = set()
    for n in targets:
        require(n in parents, f'Unreachable target: {n}')
        while parents[n] is not None:
            p = parents[n]
            edges.add((p,n))
            n = p
    return sorted(edges)
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def source_links(nodes, project, repo, sha):
    manifest=json.loads((project/'lake-manifest.json').read_text())
    version=(project/'lean-toolchain').read_text().strip().split(':')[-1]
    for row in nodes.values():
        mod=row['module']
        rel=mod.replace('.','/')+'.lean'
        link=''
        if (project/rel).is_file():
            link=f'https://github.com/{repo}/blob/{sha}/{quote(rel)}' if repo else '../../'+quote(rel)
            require(0 <= row['line'] <= len((project/rel).read_text().splitlines()),f'Bad line {row["name"]}')
        elif mod.split('.')[0] in ('Lean','Init','Std','Lake'):
            link=f'https://github.com/leanprover/lean4/blob/{version}/src/lean/{quote(rel)}'
        else:
            for pkg in manifest['packages']:
                owner=pkg['name']
                top={'mathlib':'Mathlib','batteries':'Batteries','aesop':'Aesop','Qq':'Qq','proofwidgets':'ProofWidgets','plausible':'Plausible','LeanSearchClient':'LeanSearchClient','importGraph':'ImportGraph','Cli':'Cli'}.get(owner,owner)
                if mod.split('.')[0]==top:
                    link=pkg['url'].removesuffix('.git')+'/blob/'+pkg['rev']+'/'+quote(rel); break
        row['source']=link+(f'#L{row["line"]}' if link and row['line'] else '')
        if row['project']: require(link, f'Missing project source: {row["name"]}')
def render(nodes, edges, selected, out, title, root=ROOT, premise=False):
    q=lambda s: json.dumps(s,ensure_ascii=False)
    selected=set(selected)|{n for e in edges for n in e}
    lines=['digraph proof {','graph [rankdir=TB,ranksep=0.45,nodesep=0.25,pad=0.25,bgcolor="#ffffff",labelloc=t,fontname="DejaVu Sans",fontsize=14,label='+q(title)+'];',
           'node [shape=box,style="rounded,filled",fontname="DejaVu Sans",fontsize=10,margin="0.12,0.09",color="#8da4af"];',
           'edge [color="#687f8c",arrowsize=0.65,fontname="DejaVu Sans",fontsize=8];']
    for n in sorted(selected):
        r=nodes[n]
        label=LABELS.get(n,n.removeprefix(PREFIX))
        if len(label)>58: label='\n'.join([label[:label.rfind('.',0,53)+1],label[label.rfind('.',0,53)+1:]]) if '.' in label[:53] else label
        fill='#d9f3e2' if r['kind']=='theorem' else '#e9e1fa' if r['kind']=='axiom' else '#e8eff5'
        url=r['source']
        lines.append(f'{q(n)} [label={q(label)},tooltip={q(n)},fillcolor="{fill}",URL={q(url)},target="_blank"];')
    for a,b in edges:
        require(b in deps(nodes[a]),f'Invented edge {a} -> {b}')
        roles='+'.join(name for f,name in zip(FIELDS,('type','proof/value','structure')) if b in nodes[a][f])
        lines.append(f'{q(a)} -> {q(b)} [label={q(roles)}];')
    if premise:
        lines+=['premise [label="Assumption: Sat(Boffa-ZF)",fillcolor="#ffedc4"];',f'{q(root)} -> premise [style=dashed,label="explicit premise"];']
    lines.append('}')
    dot='\n'.join(lines)+'\n'; out.with_suffix('.dot').write_text(dot)
    subprocess.run(['dot','-Tsvg','-o',str(out.with_suffix('.svg'))],input=dot.encode(),check=True)
    ET.parse(out.with_suffix('.svg'))
def main():
    pa=argparse.ArgumentParser()
    pa.add_argument('--rows',type=Path,required=True); pa.add_argument('--out',type=Path,required=True)
    pa.add_argument('--project',type=Path,default=Path('.'))
    pa.add_argument('--repo',default=''); pa.add_argument('--sha',default='')
    a=pa.parse_args()
    require(bool(a.repo)==bool(a.sha),'Use repo and sha together')
    if a.repo: require(re.fullmatch(r'[\w.-]+/[\w.-]+',a.repo) and re.fullmatch('[0-9a-f]{40}',a.sha),'Invalid Git revision')
    nodes={}
    for line in a.rows.read_text().splitlines():
        if not line.strip(): continue
        # Allow only the known extractor deprecation warning on older copies.
        if line.startswith('tools/proofgraph/Extract.lean:') and 'warning:' in line and 'isTheorem' in line: continue
        r=json.loads(line)
        require(r['name'] not in nodes,'Duplicate node')
        nodes[r['name']]=r
    for name,r in nodes.items():
        require(deps(r)<=nodes.keys(),f'Unresolved edge in {name}')
    targets=re.findall(r'^#print axioms (\S+)',(a.project/'FinalAudit.lean').read_text(),re.M)
    require(set(targets)==set(LABELS) and len(targets)==13,'Endpoint list changed')
    root=nodes[ROOT]
    require(root['kind']=='theorem' and root['hypotheses']==[{'name':'h','type':PREFIX+'Marked.Rank.BoffaZF.IsSatisfiable'}], 'Final premise changed')
    expected=PREFIX+'Marked.Rank.BoffaZF.IsSatisfiable → '+PREFIX+'Marked.Exact.Theory.IsSatisfiable ∧ '+PREFIX+'WeakBoffa.NFTheory.IsSatisfiable'
    require(' '.join(root['signature'].split())==expected,'Final statement changed')
    receipts=(a.project/'verification/FinalAudit.log').read_text()
    for name in targets:
        r=nodes[name]
        require(r['kind'] in ('theorem','definition'),f'Not a proof or definition: {name}')
        reached=walk(nodes,name)
        axs={n for n in reached if nodes[n]['kind']=='axiom'}
        require(axs==set(r['axioms'])==BASE,f'Axiom disagreement for {name}: {axs}')
        require(re.search(r"'"+re.escape(name)+r"' depends on axioms: \[propext, Classical.choice, Quot.sound\]",receipts),f'Missing kernel audit receipt {name}')
    union=set().union(*(walk(nodes,t).keys() for t in targets))
    require(union==nodes.keys(),'Graph contains nodes outside audited closure')
    require(not any(r['kind']=='axiom' and r['project'] for r in nodes.values()),'Custom project axiom')
    source_links(nodes,a.project,a.repo,a.sha)
    graph=walk(nodes,ROOT)
    require(PREFIX+'Marked.Exact.boffa_to_marked_and_NF' in root['valueDeps'],'Wrong combined theorem')
    require(PREFIX+'Marked.Exact.boffa_to_marked' in graph and PREFIX+'Marked.Exact.marked_to_NF' in graph,'Missing proof paths')
    a.out.mkdir(parents=True,exist_ok=True)
    overview=paths(graph,[t for t in targets if t in graph])
    # Other audited endpoints, e.g. the explicit empty-set theorem, are separate
    # roots, not falsely drawn as dependencies of the final theorem.
    isolated=[t for t in targets if t not in graph]
    foundations=paths(graph,BASE)
    render(nodes,overview,[ROOT,*isolated],a.out/'overview',STATEMENT+' — proof paths',premise=True)
    render(nodes,foundations,[ROOT],a.out/'foundations',STATEMENT+' — foundational dependencies',premise=True)
    raw=''.join(json.dumps(nodes[n],ensure_ascii=False,separators=(',',':'))+'\n' for n in sorted(nodes)).encode()
    comp=gzip.compress(raw,mtime=0)
    (a.out/'graph.ndjson.gz').write_bytes(comp)
    hashes={p.relative_to(a.project).as_posix():digest(p) for p in sorted(a.project.glob('StrictHomogeneity/*.lean'))}
    for name in ('StrictHomogeneity.lean','FinalAudit.lean','lean-toolchain','lakefile.toml','lake-manifest.json'):
        hashes[name]=digest(a.project/name)
    audit=dict(status='pass',root=ROOT,statement=STATEMENT,signature=root['signature'],premises=root['hypotheses'],axioms=sorted(BASE),
       targets=targets,otherAuditRoots=isolated,repo=a.repo or None,sha=a.sha or None,total=len(nodes),project=sum(r['project'] for r in nodes.values()),
       edges=sum(len(deps(r)) for r in nodes.values()),rootReachable=len(graph),overview=overview,foundations=foundations,
       graphSha256=hashlib.sha256(comp).hexdigest(),sourceSha256=hashes,
       checks=['all references resolved','all 13 endpoints match Lean axiom sets and recorded kernel audit','exact final signature and sole explicit premise','every drawn proof edge is a checked declaration reference','all project source links valid'])
    (a.out/'audit.json').write_text(json.dumps(audit,ensure_ascii=False,indent=2)+'\n')
    data={n:nodes[n] for n in sorted(nodes)}
    (a.out/'graph.js').write_text('const AUDIT='+json.dumps(audit,ensure_ascii=False)+';\nconst NODES='+json.dumps(data,ensure_ascii=False,separators=(',',':'))+';\n')
    with (a.out/'graph.js').open('a') as f:
        f.write('const DIAGRAMS='+json.dumps({k:(a.out/(k+'.svg')).read_text() for k in ('overview','foundations')},ensure_ascii=False)+';\n')
    for f in ('index.html','style.css','explorer.js'):
        (a.out/f).write_bytes((HERE/'web'/f).read_bytes())
    print(f'GRAPH_AUDIT_PASS: {len(nodes)} declarations; {audit["edges"]} edges; 13 endpoints; {len(isolated)} separate audit roots')
if __name__=='__main__': main()

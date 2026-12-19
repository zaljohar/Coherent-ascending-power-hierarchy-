#!/usr/bin/env python3
"""Check that the portable graph artifact has matching data and source links."""
import gzip, hashlib, json, sys
from pathlib import Path
from xml.etree import ElementTree as ET
site=Path(sys.argv[1])
a=json.loads((site/'audit.json').read_text())
assert a['status']=='pass' and len(a['targets'])==13
raw=(site/'graph.ndjson.gz').read_bytes()
assert hashlib.sha256(raw).hexdigest()==a['graphSha256']
rows=[json.loads(l) for l in gzip.decompress(raw).splitlines()]
assert len(rows)==a['total']
assert sum(len(set(r['typeDeps'])|set(r['valueDeps'])|set(r['extraDeps'])) for r in rows)==a['edges']
root=next(r for r in rows if r['name']==a['root'])
if a['repo']:
    prefix=f"https://github.com/{a['repo']}/blob/{a['sha']}/StrictHomogeneity/MarkedRank.lean#L"
else:
    prefix='../../StrictHomogeneity/MarkedRank.lean#L'
assert root['source'].startswith(prefix)
for name in ('overview','foundations'):
    tree=ET.parse(site/(name+'.svg'))
    links=[e.get('{http://www.w3.org/1999/xlink}href','') for e in tree.iter()]
    assert root['source'] in links
    assert (site/(name+'.dot')).stat().st_size>0
for name in ('index.html','graph.js','explorer.js','style.css'):
    assert (site/name).stat().st_size>0
print('PORTABLE_ARTIFACT_PASS')

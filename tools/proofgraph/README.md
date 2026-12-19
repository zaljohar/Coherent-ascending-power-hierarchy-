# Checked declaration dependency graph

Open [the local explorer](../../docs/dependency-graph/index.html), or download
the `dependency-graph` artifact from a successful workflow run and open its
`index.html`. No npm install or web server is needed for the generated explorer.
Choose the proof paths or foundations view; select a node to inspect its type,
direct dependencies, reverse dependencies and shortest trace from the final
theorem. Use the source link to review the declaration. Static SVGs and DOT
files, compressed NDJSON, and the audit JSON are included.

## What is checked

The extractor imports the compiled project at `--trust=0`. It reads the
kernel environment, following type expressions, proof/definition values,
projection names, constructors and recursor structure. It starts at the
thirteen declarations in `FinalAudit.lean`. The graph is the union of their
transitive reference closures, not an import graph and not a claim that every
declaration in this repository is used. The independent empty-set conclusion
is an additional audit root, not a dependency of the final theorem. Library
nodes include source links when their module is resolved; external signatures
are intentionally omitted from the offline explorer.

The Python audit recomputes all reachable axioms for each endpoint, compares
them with both Lean's collected axioms and the kernel verification log, checks
the exact final implication and explicit premise, validates project source
ranges, and rejects dangling references. Static proof paths contain only
actual graph edges, with one expressly labeled dashed edge for the premise.
It records hashes for the proof sources and graph export. This is a graph
audit, not a second independent kernel-expression exporter. The unchanged
Lean proof is still checked by `scripts/verify.sh`.

## Reproduce locally

Install Lean as pinned in `lean-toolchain`, the pinned mathlib dependencies,
Python 3, Node.js and Graphviz (with DejaVu fonts). Run:
```sh
lake exe cache get Mathlib.ModelTheory.Satisfiability Mathlib.Tactic
bash scripts/verify.sh
bash tools/proofgraph/build.sh docs/dependency-graph
```
For fully pinned GitHub source links use
`bash tools/proofgraph/build.sh docs/dependency-graph OWNER/REPO "$(git rev-parse HEAD)"`.

## GitHub Actions

The workflow runs on push, pull request, and manual dispatch. It uploads
`lean-verification` (kernel evidence) and, after successful proof and graph
audits, `dependency-graph` (the self-contained explorer and static diagrams).
CI uses the actual triggering checkout SHA for source links.

## GitHub Pages publication

In the new repository, open **Settings → Pages** and set the publishing
source to **GitHub Actions**. Run the workflow on the default branch.
The deployment job depends on the successful kernel verification and graph
audit. It publishes the resulting explorer at the repository's Pages root;
pull requests and non-default branches do not deploy. Both downloadable
artifacts remain available. The deployment environment is named `github-pages`.

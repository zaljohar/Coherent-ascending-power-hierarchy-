# Coherent ascending powers with marked empty representatives

This Lean project establishes the relative satisfiability of the exact first-order hierarchy from Boffa-ZF, and its direct interpretation of full NF. It uses one external total shift (F), not a graph which is a set of the ambient ZF model.

## Exact signature and axioms

The language has logical equality; the binary relation `∈`; the unary function `F`; constants A, ω, P_i, n_i, and e_i for each external natural i (the e_i notation denotes the empty representative at P_(i+1)). All axioms and individual schema instances are finite first-order sentences. There is no internal index variable for the family of tier constants.

The first nine axiom groups are the ordinary pure ZF Extensionality, Empty Set, Pairing, Union, Power Set, Infinity, Foundation, full Separation and full Replacement (only formulas of the pure membership language in the last two). No Choice and no F-Separation/F-Replacement are assumed.

Definitions: Sub(x,y) means ∀t(t∈x → t∈y). Pair(p,x,y) means ∀t(t∈p ↔ t=x ∨ t=y). Succ(x,y) means ∀t(t∈y ↔ t∈x ∨ t=x). Ind(s) means n_0∈s ∧ ∀x(x∈s → ∀y(Succ(x,y) → y∈s)). Equino(a,b) means ∃g such that for each x∈a there is a unique y∈b with ⟨x,y⟩∈g and for each y∈b there is a unique x∈a with ⟨x,y⟩∈g; ⟨x,y⟩ is the Kuratowski pair {{x},{x,y}}, definable using Pair. Extraneous graph entries are immaterial; pure Separation discards them. These are abbreviations only.

10. Zero: ∀x ¬x∈n_0.
11. Numerals: Succ(n_i,n_(i+1)), each i.
12. First empty representative: e_0=n_0.
13. Later empty representatives: Pair(e_(i+1),n_0,n_(i+1)), each i.
14. Natural numbers: ∀x(x∈ω ↔ ∀s(Ind(s) → x∈s)).
15. Infinite base: ∀n(n∈ω → ¬Equino(n,A)).
16. Base tier: ∀y(y∈P_0 ↔ ∃x∃s(x∈A ∧ Pair(s,x,x) ∧ Pair(y,n_0,s))).
17. First power: ∀y(y∈P_1 ↔ Sub(y,P_0)).
18. Marked powers: ∀y(y∈P_(i+2) ↔ ((Sub(y,P_(i+1)) ∧ y≠n_0) ∨ y=e_(i+1))), each i.
19. Disjointness: ∀x(x∈P_i → ¬x∈P_j), each i<j.
20. Shift range: ∀x(x∈P_i → F(x)∈P_(i+1)), each i.
21. Shift injectivity: ∀x∀y((x∈P_i ∧ y∈P_i ∧ F(x)=F(y)) → x=y), each i.
22. Shift surjectivity: ∀y(y∈P_(i+1) → ∃x(x∈P_i ∧ F(x)=y)), each i.
23. Coherence: ∀x∀y((x∈P_i ∧ y∈P_(i+1)) → ((x∈y ∧ y≠e_i) ↔ (F(x)∈F(y) ∧ F(y)≠e_(i+1)))), each i.

Thus P0={{∅,{x}}:x∈A}, P1=P(P0), P2=(P(P1)−{∅})∪{{∅,1}}, P3=(P(P2)−{∅})∪{{∅,2}}, etc. e_0=∅, e_1={∅,1}, e_2={∅,2}, etc. There are no auxiliary payload tiers in the target signature.

The notation E_i(x,y) abbreviates x∈P_i ∧ y∈P_(i+1) ∧ x∈y ∧ y≠e_i. Suppressing the tier conditions where the types are specified yields the formula used in axiom 23. The marker exclusion is essential: e_1 contains ∅, which belongs to P1, yet e_1 is supposed to represent the empty subset. A single global relation on an external union of the tiers need not be a first-order definable relation. The indexed formulas are finite. On ordinary nonempty subsets, coherence is exactly the direct-image equation with F; on empty representatives it instead gives F(e_i)=e_(i+1).

## Proof

In a model M of pure ZF + the three Boffa axioms (j bijective, membership automorphism, and a Scott cardinal κ shifted to the Scott cardinal of the powerset of a representative a∈κ), obtain an internally coded bijection j(a) → P(a). The source comparator is the usual strict rank comparison: some cumulative hierarchy level contains x but not y. The main theorem is uniform in the choice of pure rank-comparison formula, and the file MarkedRank instantiates it.

Put B_0=a and B_(i+1)=P(B_i). Applying j and lifting internal bijections to powersets by pure Separation produces external bijections s_i:B_i→B_(i+1) with x∈y iff s_i(x)∈s_(i+1)(y). The source a is internally infinite: the imported theorem boffa_not_finite proves this by internally coloring finite-cardinal power edges in two colors, each edge flipping the color, while j preserves the pure definable coloring. The proof covers nonstandard natural numbers of M, not just standard finite ordinals.

Choose A={{x}:x∈a}; this specific witness ensures disjointness. The internal bijection a→P0 is x↦{∅,{{x}}}. Extend the recoding inductively. If h_i:B_i→P_i is an internally coded bijection, its powerset lift maps y to h_i[y]. At the transition to P1 leave the full powerset alone. At every later transition replace the empty lifted set with e_i; all other lifted sets are left alone. The marker e_i is not in the ordinary powerset at that transition (it contains either a positive numeral absent from P1 or ∅ absent from subsequent tiers). The replacement is an internal bijection on the indicated extensions. Pure Replacement and Separation suffice for these images. Consequently h_(i+1) preserves the intended typed membership:
x∈y ↔ E_i(h_i(x),h_(i+1)(y)).

Disjointness: every element of P0 contains ∅ and has exactly two distinct members, the other member being a double singleton with no ∅ as member. No singleton belongs to P0. P1 contains ∅, but no positive finite numeral, because every positive numeral contains ∅ and ∅∉P0. P2 and all later tiers omit ∅. A positive marker cannot be an ordinary subset of any tier: it contains ∅, and in the exceptional case P1 it also contains a positive numeral. Distinct markers are distinct since the positive numerals are distinct. No positive marker belongs to P0 because its nonzero member contains ∅, whereas the nonzero member of a base doubleton does not. P0 and P1 are disjoint by ∅∉P0; P0 and P2 are disjoint because the double singleton member of any base doubleton is not in P1 (its singleton member is not in P0). P0 is disjoint from higher ordinary subsets because ∅ is absent from their preceding tiers. Finally, two ordinary nonempty subsets belonging to different positive tiers could coincide only if some member belonged to both predecessor tiers. Induction on the larger tier index excludes this. Thus every pair of tiers is disjoint.

Transport s_i along the h_i: F_i=h_(i+1)∘s_i∘h_i^{-1}. Disjointness lets us take the union of these functions externally, and extend by the identity off all tiers. The resulting total F satisfies the exact range, injectivity, surjectivity and coherence axioms. No internal set graph for F is asserted. This is the relative model construction.

## NF interpretation, valid in every model of the exact target

Domain: P0. Equality: ambient equality. Membership: x R y iff x∈F(y) and F(y)≠e_0. The marker e_0=∅ has no members so the exclusion is redundant at this first stage. By bijectivity there is a unique preimage of e_0; it is exactly the NF-empty set.

Extensionality follows from ambient extensionality, since every F(y) is a subset of P0, and from injectivity of F there. Each adjacent pair of stages similarly represents every subset exactly once (the empty subset via its marker).

For any stratified formula, choose an integer type assignment and shift all types upwards by a common sufficiently large integer to make every type nonnegative, including bound variables. Send a variable at type i to its image under i iterations of F. Replace a membership atom from type i to type i+1 by E_i; replace equality by ambient equality, preserve Boolean operations, and relativize each quantifier to its assigned tier. Induction on the formula, using coherence and the bijective transports, proves equivalence with the original formula in the collapsed structure. The translated formula contains no F, only ambient membership, equality, and set parameters (including the tiers and markers).

Apply pure Separation on the tier of the comprehension variable. Its extension is represented by an element of the next tier, with the corresponding empty representative when the extension is empty. Transport that representative back to P0 using the external bijections. This witnesses the full stratified comprehension scheme of NF, including the case of the contradictory formula x≠x.

## Formal endpoints and checking

- `Marked.Exact.Theory` is a literal mathlib first-order theory.
- `Marked.Exact.boffa_to_marked` is its relative satisfiability theorem, uniform in the rank-comparison formula.
- `Marked.Exact.interpret_model` proves extensionality and every stratified comprehension instance for the explicitly defined collapsed relation in every exact target model.
- `Marked.Exact.interpreted_empty` proves existence and uniqueness of the interpreted empty set.
- `Marked.Exact.marked_to_NF` proves satisfiability of the pure first-order NF theory.
- `Marked.Rank.final` instantiates the ordinary rank formula and proves both satisfiability conclusions from Boffa-ZF satisfiability as the sole premise.

Relative syntactic consistency follows by the ordinary first-order soundness and completeness theorem. The formal endpoints are semantic satisfiability implications, not a mechanized proof calculus and Gödel-numbered Con predicate. Classical.choice in the Lean metatheory is not the Axiom of Choice in the object theory.

Toolchain: Lean 4.24.0, mathlib v4.24.0 (manifest pinned). To verify, obtain the mathlib cache, then run `bash scripts/verify.sh`. This checks each project module in dependency order with `--trust=0` and performs a transitive logical-axiom audit. The final allowed logical axioms are propext, Classical.choice, and Quot.sound.

## Dependency graph

![Proof dependency paths](docs/dependency-graph/overview.svg)

[Open the offline proof explorer](docs/dependency-graph/index.html) ·
[Proof paths (SVG)](docs/dependency-graph/overview.svg) ·
[Foundations (SVG)](docs/dependency-graph/foundations.svg) ·
[Graph audit](docs/dependency-graph/audit.json)

The explorer shows checked declaration references reachable from the thirteen
audited endpoints, with searchable names, exact project signatures, direct
and reverse dependencies, and traces from the final theorem. The CI workflow
uploads both the kernel verification evidence and the graph explorer as
separate artifacts, with source links pinned to the checked commit. The successful default-branch workflow also publishes the explorer through GitHub Pages. Enable **Settings → Pages → Source: GitHub Actions** before the first deployment. See [reproduction details](tools/proofgraph/README.md).

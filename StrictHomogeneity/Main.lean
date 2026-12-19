import StrictHomogeneity.ZFSource

namespace StrictHomogeneity

/-- Semantic satisfiability of full simple type theory with typical ambiguity.
The witness gives nonempty sorts, extensionality, comprehension for every
typed formula with parameters, and ambiguity for every typed sentence. -/
def TSTAmbSatisfiable : Prop :=
  ∃ (M : Type) (E : M → M → Prop), Nonempty (TypedFml.AmbiguousTower E)

namespace DefinableMaps

/-- Model-existence presentation of the Boffa source; cmp is a pure
first-order formula for rank comparison. In particular it can be the
ordinary ZF rank comparison. No axiom about cmp is needed in the proof. -/
def BoffaSatisfiableWithRank (S : Set (Fml Empty 0)) (cmp : Fml Empty 2) : Prop :=
  ∃ (M : Type) (_ : Nonempty M) (E : M → M → Prop),
    (∀ φ ∈ S, φ.eval E Empty.elim Fin.elim0) ∧
    ∃ (hpair : HasPairs E) (j : M ≃ M),
      (∀ x y, E (j x) (j y) ↔ E x y) ∧
      ScottShift hpair (fun x y => cmp.eval E Empty.elim ![x,y]) j

/-- The source-to-hierarchy bridge, independent of any NF endpoint.
All axioms of S are retained. -/
theorem boffa_to_hierarchy (S : Set (Fml Empty 0)) (cmp : Fml Empty 2)
    (hZF : SourceAxioms S)
    (h : BoffaSatisfiableWithRank S cmp) :
    Satisfiable (FullTheory S) := by
  obtain ⟨M,hne,E,hS,hpair,j,hj,hshift⟩ := h
  letI := hne
  exact scott_from_pure_ZF S hZF hS j hj
    (fun x y => cmp.eval E Empty.elim ![x,y]) hshift

/-- The principal checked result: from the Boffa semantic source, obtain
the inverted homogeneous hierarchy and, THROUGH that hierarchy,
a model of full TST + typical ambiguity.

The axiom-inclusion premises are ordinary ZF axioms and schemes.
Specker's 1962 theorem is invoked only in the accompanying mathematical
corollary, not as an axiom or a Lean hypothesis. -/
theorem boffa_to_hierarchy_and_TSTAmb (S : Set (Fml Empty 0))
    (cmp : Fml Empty 2) (hZF : SourceAxioms S)
    (hsep : ∀ n (φ : Fml Empty (n+1)), separationSentence φ ∈ S)
    (hempty : emptySentence ∈ S)
    (h : BoffaSatisfiableWithRank S cmp) :
    Satisfiable (FullTheory S) ∧ TSTAmbSatisfiable := by
  have hh := boffa_to_hierarchy S cmp hZF h
  exact ⟨hh, fullTheory_to_ambiguousTower S hsep hZF.2.1 hempty hh⟩

theorem boffa_to_TSTAmb (S : Set (Fml Empty 0)) (cmp : Fml Empty 2)
    (hZF : SourceAxioms S)
    (hsep : ∀ n (φ : Fml Empty (n+1)), separationSentence φ ∈ S)
    (hempty : emptySentence ∈ S)
    (h : BoffaSatisfiableWithRank S cmp) :
    TSTAmbSatisfiable :=
  (boffa_to_hierarchy_and_TSTAmb S cmp hZF hsep hempty h).2

end DefinableMaps
end StrictHomogeneity

namespace StrictHomogeneity

/-- A weaker pure ambient theory can be obtained without changing any
hierarchy or homogeneity axiom (e.g. ZF with Foundation removed). -/
theorem fullTheory_reduct {S T : Set (Fml Empty 0)} (hTS : T ⊆ S)
    (h : Satisfiable (FullTheory S)) : Satisfiable (FullTheory T) := by
  apply h.mono
  rintro _ ⟨φ, hφ, rfl⟩
  refine ⟨φ, ?_, rfl⟩
  cases hφ with
  | ambient ha => exact .ambient (hTS ha)
  | extensionality => exact .extensionality
  | singletons => exact .singletons
  | tower i => exact .tower i
  | homogeneity ψ hp i => exact .homogeneity ψ hp i

/-- The strictly predicative variant also suffices for full TST + Amb,
by the checked compactness equivalence. -/
theorem strictTheory_to_TSTAmb (S : Set (Fml Empty 0))
    (hsep : ∀ n (φ : Fml Empty (n+1)), separationSentence φ ∈ S)
    (hpower : powerSetSentence ∈ S) (hempty : emptySentence ∈ S)
    (h : Satisfiable (StrictTheory S)) : TSTAmbSatisfiable :=
  fullTheory_to_ambiguousTower S hsep hpower hempty
    (strict_satisfiable_implies_full S h)

namespace DefinableMaps

/-- Explicitly allow a reduct, in particular S = ZF and T = ZF minus
Foundation. The TST witness is obtained from the reduced hierarchy. -/
theorem boffa_to_reduct_and_TSTAmb (S T : Set (Fml Empty 0))
    (cmp : Fml Empty 2) (hZF : SourceAxioms S) (hTS : T ⊆ S)
    (hsep : ∀ n (φ : Fml Empty (n+1)), separationSentence φ ∈ T)
    (hpower : powerSetSentence ∈ T) (hempty : emptySentence ∈ T)
    (h : BoffaSatisfiableWithRank S cmp) :
    Satisfiable (FullTheory T) ∧ TSTAmbSatisfiable := by
  have hh := fullTheory_reduct hTS (boffa_to_hierarchy S cmp hZF h)
  exact ⟨hh, fullTheory_to_ambiguousTower T hsep hpower hempty hh⟩

end DefinableMaps
end StrictHomogeneity

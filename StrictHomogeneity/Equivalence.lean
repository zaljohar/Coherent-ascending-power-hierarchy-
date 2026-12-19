import StrictHomogeneity.Theory

namespace StrictHomogeneity

open FirstOrder Language

/-- A finite family of eventual assertions has a common threshold. -/
theorem finite_uniform_bound {α : Type*} (s : Finset α) (Q : α → ℕ → Prop)
    (h : ∀ a ∈ s, ∃ K, ∀ N, K ≤ N → Q a N) :
    ∃ K, ∀ N, K ≤ N → ∀ a ∈ s, Q a N := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨Ka, hKa⟩ := h a (Finset.mem_insert_self _ _)
      obtain ⟨Ks, hKs⟩ := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
      refine ⟨max Ka Ks, fun N hN b hb => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact hKa N (le_trans (le_max_left _ _) hN)
      · exact hKs N (le_trans (le_max_right _ _) hN) b hb

/-- Each individual full axiom holds in every sufficiently shifted copy of a strict model. -/
theorem eventually_shifted_axiom {M : Type*} {E : M → M → Prop} {A : ℕ → M}
    {S : Set (Fml Empty 0)}
    (hT : ∀ φ ∈ StrictTheory S, φ.eval E A Fin.elim0)
    {σ : Fml ℕ 0} (hσ : σ ∈ FullTheory S) :
    ∃ K : ℕ, ∀ N, K ≤ N → σ.eval E (fun i => A (N + i)) Fin.elim0 := by
  have he : Extensional E := by
    simpa using hT _ Axiom.extensionality
  have hs : HasSingletons E := by
    simpa using hT _ Axiom.singletons
  have hA : Tower E A := by
    intro i
    simpa using hT _ (Axiom.tower i)
  have hH : Homogeneous E A StrictPredicative := by
    intro φ hφ i
    simpa using hT _ (Axiom.homogeneity φ hφ i)
  cases hσ with
  | ambient hφ =>
      refine ⟨0, fun N _ => ?_⟩
      simpa using hT _ (Axiom.ambient hφ)
  | extensionality =>
      refine ⟨0, fun N _ => ?_⟩
      simpa using hT _ Axiom.extensionality
  | singletons =>
      refine ⟨0, fun N _ => ?_⟩
      simpa using hT _ Axiom.singletons
  | tower i =>
      refine ⟨0, fun N _ => ?_⟩
      simpa [Nat.add_assoc] using hA (N + i)
  | homogeneity φ hφ i =>
      obtain ⟨k, hk⟩ := eventual_homogeneity he hs hA hH hφ
      refine ⟨k, fun N hN => ?_⟩
      have h := hk (N + i) (by omega)
      simpa [Nat.add_assoc] using h

/-- Before compactness: every finite full fragment is realized on a tail
of the given model, with precisely the same membership relation. -/
theorem finite_full_fragment_on_tail {M : Type*} {E : M → M → Prop} {A : ℕ → M}
    {S : Set (Fml Empty 0)}
    (hT : ∀ φ ∈ StrictTheory S, φ.eval E A Fin.elim0)
    (s : Finset (Fml ℕ 0)) (hs : (s : Set _) ⊆ FullTheory S) :
    ∃ K, ∀ N, K ≤ N → ∀ φ ∈ s, φ.eval E (fun i => A (N + i)) Fin.elim0 := by
  exact finite_uniform_bound s _ (fun φ hφ => eventually_shifted_axiom hT (hs hφ))

/-- The substantial direction. This invokes mathlib's PROVED first-order compactness theorem.
There is no compactness hypothesis, no translation hypothesis, and no new axiom.
-/
theorem strict_satisfiable_implies_full (S : Set (Fml Empty 0))
    (h : Satisfiable (StrictTheory S)) : Satisfiable (FullTheory S) := by
  obtain ⟨M⟩ := h
  let E : M → M → Prop := relation M
  let A : ℕ → M := constants M
  have hT : ∀ φ ∈ StrictTheory S, φ.eval E A Fin.elim0 :=
    fun φ hφ => model_realizes M hφ
  apply Theory.isSatisfiable_iff_isFinitelySatisfiable.2
  intro Δ hΔ
  have hevent : ∀ σ ∈ Δ, ∃ K : ℕ, ∀ N, K ≤ N →
      ∃ φ : Fml ℕ 0, φ.toFO = σ ∧ φ.eval E (fun i => A (N + i)) Fin.elim0 := by
    intro σ hσ
    obtain ⟨φ, hφ, rfl⟩ := hΔ hσ
    obtain ⟨K, hK⟩ := eventually_shifted_axiom hT hφ
    exact ⟨K, fun N hN => ⟨φ, rfl, hK N hN⟩⟩
  obtain ⟨K, hK⟩ := finite_uniform_bound Δ _ hevent
  letI := structureOn E (fun i => A (K + i))
  haveI : M ⊨ (Δ : language.Theory) := ⟨by
    intro σ hσ
    obtain ⟨φ, rfl, hφ⟩ := hK K le_rfl σ hσ
    exact (Fml.realize_sentence_toFO φ).2 hφ⟩
  exact Theory.Model.isSatisfiable M

theorem full_satisfiable_implies_strict (S : Set (Fml Empty 0))
    (h : Satisfiable (FullTheory S)) : Satisfiable (StrictTheory S) := by
  apply h.mono
  rintro _ ⟨φ, hφ, rfl⟩
  exact ⟨φ, strictTheory_subset_fullTheory S hφ, rfl⟩

/-- Main theorem: strict predicative and unrestricted stratified tower
homogeneity are equisatisfiable over any pure-language ambient theory S,
with Extensionality and singleton existence included on both sides.
All tower indices are external natural numbers.
-/
theorem strict_iff_full_equisatisfiable (S : Set (Fml Empty 0)) :
    Satisfiable (StrictTheory S) ↔ Satisfiable (FullTheory S) :=
  ⟨strict_satisfiable_implies_full S, full_satisfiable_implies_strict S⟩

end StrictHomogeneity

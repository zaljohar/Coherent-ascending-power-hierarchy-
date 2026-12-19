import StrictHomogeneity.TypedAmbiguity

namespace StrictHomogeneity

noncomputable def exchange {M : Type} {C D : M → Prop}
    (h : {x // C x} ≃ {x // D x}) : M → M := by
  classical
  exact fun x => if hx : C x then (h ⟨x,hx⟩).val
    else if hx : D x then (h.symm ⟨x,hx⟩).val else x

theorem exchange_involutive {M : Type} {C D : M → Prop}
    (h : {x // C x} ≃ {x // D x}) (hd : ∀ x, C x → ¬ D x) :
    Function.Involutive (exchange h) := by
  classical
  intro x
  by_cases hc : C x
  · have hy := (h ⟨x,hc⟩).property
    have hn : ¬ C (h ⟨x,hc⟩).val := fun hh => hd _ hh hy
    simp only [exchange, dif_pos hc, dif_neg hn, dif_pos hy]
    exact congrArg Subtype.val (h.symm_apply_apply ⟨x,hc⟩)
  · by_cases hy : D x
    · have hh := (h.symm ⟨x,hy⟩).property
      simp only [exchange, dif_neg hc, dif_pos hy, dif_pos hh]
      exact congrArg Subtype.val (h.apply_symm_apply ⟨x,hy⟩)
    · simp [exchange, hc, hy]

noncomputable def exchangeEquiv {M : Type} {C D : M → Prop}
    (h : {x // C x} ≃ {x // D x}) (hd : ∀ x, C x → ¬ D x) : M ≃ M :=
  ⟨exchange h, exchange h, exchange_involutive h hd, exchange_involutive h hd⟩

theorem exchangeEquiv_maps {M : Type} {C D : M → Prop}
    (h : {x // C x} ≃ {x // D x}) (hd : ∀ x, C x → ¬ D x)
    (x : M) : C x ↔ D (exchangeEquiv h hd x) := by
  classical
  change C x ↔ D (exchange h x)
  by_cases hc : C x
  · simp only [exchange, hc, true_iff]
    exact (h ⟨x,hc⟩).property
  · by_cases hy : D x
    · have hh := (h.symm ⟨x,hy⟩).property
      simp [exchange, hc, hy, hd _ hh]
    · simp [exchange, hc, hy]

/-- The closure property of the class of pure-language definable bijections
in a ZF model. This file takes that metatheorem as a semantic interface. -/
structure LiftSystem {M : Type} (E : M → M → Prop) where
  admitted : (M ≃ M) → Prop
  lift : ∀ p, admitted p → ∃ q, admitted q ∧
    ∀ x y, E (p x) (q y) ↔ E x y

noncomputable def LiftSystem.next {M : Type} {E : M → M → Prop}
    (L : LiftSystem E) (p : {p // L.admitted p}) : {p // L.admitted p} :=
  ⟨Classical.choose (L.lift p.val p.property),
    (Classical.choose_spec (L.lift p.val p.property)).1⟩

theorem LiftSystem.next_mem {M : Type} {E : M → M → Prop}
    (L : LiftSystem E) (p : {p // L.admitted p}) (x y : M) :
    E (p.val x) ((L.next p).val y) ↔ E x y :=
  (Classical.choose_spec (L.lift p.val p.property)).2 x y

noncomputable def data_from_seed {M : Type} {E : M → M → Prop}
    (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (hp : HasPowerSets E) (he : Extensional E)
    (b c : M) (hc : IsPowerSet E c b)
    (h : {x // E x (j b)} ≃ {x // E x c})
    (hd : ∀ x, E x (j b) → ¬ E x c)
    (L : LiftSystem E) (hL : L.admitted (exchangeEquiv h hd)) :
    BoffaPermutationData E := by
  classical
  let P : M → M := fun a => Classical.choose (hp a)
  let B : ℕ → M := fun k => (P^[k]) b
  have hB (k : ℕ) : IsPowerSet E (B (k+1)) (B k) := by
    change IsPowerSet E ((P^[k+1]) b) ((P^[k]) b)
    rw [Function.iterate_succ_apply']
    exact Classical.choose_spec (hp _)
  have h0 : B 0 = b := rfl
  have h1 : B 1 = c := he _ _ (fun z => (hB 0 z).trans (hc z).symm)
  let s : {p // L.admitted p} := ⟨exchangeEquiv h hd, hL⟩
  let p : ℕ → {p // L.admitted p} := fun k => (L.next^[k]) s
  refine ⟨j, hj, fun k => (p k).val, ?_, B, hB, ?_⟩
  · intro k x y
    have hn : p (k+1) = L.next (p k) := by
      simp only [p, Function.iterate_succ_apply']
    change E ((p k).val x) ((p (k+1)).val y) ↔ E x y
    rw [hn]
    exact L.next_mem (p k) x y
  · intro x
    rw [h0, h1]
    exact exchangeEquiv_maps h hd x

end StrictHomogeneity

#print axioms StrictHomogeneity.data_from_seed

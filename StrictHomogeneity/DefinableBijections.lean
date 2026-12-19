import StrictHomogeneity.DefinableMaps

namespace StrictHomogeneity
namespace DefinableMaps

variable {M : Type} {E : M → M → Prop}

/-- A bijection of the extensions of two internal sets with a pure-definable
graph (parameters are internal sets). -/
structure InternalBijection (E : M → M → Prop) (a b : M) where
  equiv : {x // E x a} ≃ {x // E x b}
  graph : DefRel E (fun x y => ∃ hx : E x a, (equiv ⟨x,hx⟩).val = y)

def InternalBijection.rel {a b : M} (h : InternalBijection E a b) (x y : M) : Prop :=
  ∃ hx : E x a, (h.equiv ⟨x,hx⟩).val = y

theorem InternalBijection.rel_left {a b : M} (h : InternalBijection E a b) {x y : M}
    (hh : h.rel x y) : E x a := hh.1

theorem InternalBijection.rel_right {a b : M} (h : InternalBijection E a b) {x y : M}
    (hh : h.rel x y) : E y b := by
  obtain ⟨hx, rfl⟩ := hh
  exact (h.equiv ⟨x,hx⟩).property

noncomputable def InternalBijection.symm {a b : M} (h : InternalBijection E a b) :
    InternalBijection E b a where
  equiv := h.equiv.symm
  graph := by
    apply def_congr (def_rel_apply h.graph (.var 1) (.var 0))
    intro v
    change h.rel (v 1) (v 0) ↔ ∃ hx : E (v 0) b, (h.equiv.symm ⟨v 0,hx⟩).val = v 1
    constructor
    · rintro ⟨hx,hh⟩
      have hy : E (v 0) b := h.rel_right ⟨hx,hh⟩
      refine ⟨hy, ?_⟩
      have heq : h.equiv ⟨v 1,hx⟩ = ⟨v 0,hy⟩ := Subtype.ext hh
      rw [← heq, Equiv.symm_apply_apply]
    · rintro ⟨hy,hh⟩
      have hx : E (v 1) a := hh ▸ (h.equiv.symm ⟨v 0,hy⟩).property
      refine ⟨hx, ?_⟩
      have heq : h.equiv.symm ⟨v 0,hy⟩ = ⟨v 1,hx⟩ := Subtype.ext hh
      rw [← heq, Equiv.apply_symm_apply]

noncomputable def InternalBijection.trans {a b c : M}
    (h : InternalBijection E a b) (g : InternalBijection E b c) :
    InternalBijection E a c where
  equiv := h.equiv.trans g.equiv
  graph := by
    apply def_congr (def_ex (def_and (def_rel_apply h.graph (.var 0) (.var 2))
      (def_rel_apply g.graph (.var 2) (.var 1))))
    intro v
    change (∃ z, h.rel (v 0) z ∧ g.rel z (v 1)) ↔
      ∃ hx : E (v 0) a, (g.equiv (h.equiv ⟨v 0,hx⟩)).val = v 1
    constructor
    · rintro ⟨z,⟨hx,rfl⟩,⟨hy,hh⟩⟩
      exact ⟨hx,hh⟩
    · rintro ⟨hx,hh⟩
      exact ⟨_,⟨hx,rfl⟩,⟨_,hh⟩⟩

theorem exchange_definable {a b : M} (h : InternalBijection E a b)
    (hd : ∀ x, E x a → ¬ E x b) :
    DefMap E (exchangeEquiv h.equiv hd) := by
  apply def_congr (def_or (def_or h.graph (def_rel_apply h.graph (.var 1) (.var 0)))
    (def_and (def_not (def_mem (.var 0) (.constant a)))
      (def_and (def_not (def_mem (.var 0) (.constant b))) (def_eq (.var 0) (.var 1)))))
  intro v
  change (h.rel (v 0) (v 1) ∨ h.rel (v 1) (v 0)) ∨
    (¬ E (v 0) a ∧ ¬ E (v 0) b ∧ v 0 = v 1) ↔
      exchange h.equiv (v 0) = v 1
  classical
  by_cases ha : E (v 0) a
  · have hn : ¬ E (v 0) b := hd _ ha
    have hnot : ¬ h.rel (v 1) (v 0) := fun hh => hn (h.rel_right hh)
    simp only [hnot, or_false, ha, not_true_eq_false, false_and]
    simp [exchange, ha, InternalBijection.rel]
  · by_cases hb : E (v 0) b
    · have hnot : ¬ h.rel (v 0) (v 1) := fun hh => ha (h.rel_left hh)
      simp only [hnot, false_or, ha, not_false_eq_true, hb, not_true_eq_false,
        false_and, and_false, or_false, exchange, dif_neg ha, dif_pos hb]
      change h.rel (v 1) (v 0) ↔ (h.equiv.symm ⟨v 0,hb⟩).val = v 1
      constructor
      · rintro ⟨hx,hh⟩
        have heq : h.equiv ⟨v 1,hx⟩ = ⟨v 0,hb⟩ := Subtype.ext hh
        rw [← heq, Equiv.symm_apply_apply]
      · intro hh
        have hx : E (v 1) a := hh ▸ (h.equiv.symm ⟨v 0,hb⟩).property
        refine ⟨hx, ?_⟩
        have heq : h.equiv.symm ⟨v 0,hb⟩ = ⟨v 1,hx⟩ := Subtype.ext hh
        rw [← heq, Equiv.apply_symm_apply]
    · have hnot : ¬ h.rel (v 0) (v 1) := fun hh => ha (h.rel_left hh)
      have hnot' : ¬ h.rel (v 1) (v 0) := fun hh => hb (h.rel_right hh)
      simp [exchange, ha, hb, hnot, hnot']

theorem definable_seed_to_full (S : Set (Fml Empty 0))
    {M : Type} [Nonempty M] {E : M → M → Prop}
    (hS : ∀ φ ∈ S, φ.eval E Empty.elim Fin.elim0)
    (hp : HasPowerSets E) (he : Extensional E) (hs : HasSingletons E)
    (hr : ParamReplacement E)
    (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (b c : M) (hc : IsPowerSet E c b)
    (h : InternalBijection E (j b) c)
    (hd : ∀ x, E x (j b) → ¬ E x c) :
    Satisfiable (FullTheory S) :=
  seed_to_full_hierarchy S hS hp he hs j hj b c hc h.equiv hd
    (liftSystem he hr) (exchange_definable h hd)

end DefinableMaps
end StrictHomogeneity

#print axioms StrictHomogeneity.DefinableMaps.definable_seed_to_full

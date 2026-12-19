import StrictHomogeneity.InternalCardinals

namespace StrictHomogeneity
namespace Untagged
open DefinableMaps
variable {M : Type} {E : M → M → Prop}
namespace ZFKit
variable {K : ZFKit E}
namespace NatDomain
variable (N : NatDomain K) [Nonempty M]

theorem zero_or_mem {x : M} (hx : E x N.w) : x = K.zero ∨ E K.zero x := by
  apply N.induction (p := fun x => x = K.zero ∨ E K.zero x) _ (Or.inl rfl) _ x hx
  · exact def_or (def_eq (.var 0) (.constant K.zero)) (def_mem (.constant K.zero) (.var 0))
  · intro x hx ih
    right
    apply (K.succ_mem _ _).2
    exact ih.elim (fun h => Or.inr h.symm) Or.inl

theorem succ_le_of_mem {y : M} (hy : E y N.w) : ∀ x, E x y → K.succ x = y ∨ E (K.succ x) y := by
  apply N.induction (p := fun y => ∀ x, E x y → K.succ x = y ∨ E (K.succ x) y) _
    (fun x h => False.elim (K.zero_spec x h)) _ y hy
  · apply def_congr (def_all (def_imp (def_mem (.var 1) (.var 0))
      (def_ex (def_and (K.def_succ (.var 1) (.var 2))
        (def_or (def_eq (.var 2) (.var 0)) (def_mem (.var 2) (.var 0)))))))
    intro v
    simp [Atom.eval,Fin.snoc]
  · intro y hy ih x hx
    rcases (K.succ_mem _ _).1 hx with h|rfl
    · right
      apply (K.succ_mem _ _).2
      exact (ih _ h).symm
    · exact Or.inl rfl

theorem trichotomy {x y : M} (hx : E x N.w) (hy : E y N.w) :
    x = y ∨ E x y ∨ E y x := by
  apply N.induction (p := fun x => x = y ∨ E x y ∨ E y x) _ _ _ x hx
  · exact def_or (def_eq (.var 0) (.constant y))
      (def_or (def_mem (.var 0) (.constant y)) (def_mem (.constant y) (.var 0)))
  · rcases N.zero_or_mem hy with h|h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h)
  · intro x hx ih
    rcases ih with rfl|h|h
    · exact Or.inr (Or.inr ((K.succ_mem _ _).2 (Or.inr rfl)))
    · rcases N.succ_le_of_mem hy x h with hh|hh
      · exact Or.inl hh
      · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr ((K.succ_mem _ _).2 (Or.inl h)))

end NatDomain

/-- Delete the top source point and, if necessary, replace the top target
value by the value at the removed source point. This implements the
finite pigeonhole induction with internal definable maps. -/
noncomputable def shrink_inj {n m : M} (h : InternalInjection E (K.succ n) (K.succ m)) :
    InternalInjection E n m := by
  classical
  let z := (h.f ⟨n,(K.succ_mem _ _).2 (Or.inr rfl)⟩).val
  let f0 (x : {x // E x n}) : {x // E x (K.succ m)} :=
    h.f ⟨x.val,(K.succ_mem _ _).2 (Or.inl x.property)⟩
  have hz (x : {x // E x n}) : (f0 x).val ≠ z := by
    intro hxy
    have h' : x.val = n := congrArg (fun u : {u // E u (K.succ n)} => u.val) (h.injective (Subtype.ext hxy))
    have hh := x.property
    rw [h'] at hh
    exact K.no_self n hh
  have hval (x : {x // E x n}) : E (if (f0 x).val = m then z else (f0 x).val) m := by
    by_cases hh : (f0 x).val = m
    · have hz' : z ≠ m := fun h' => hz x (hh.trans h'.symm)
      have hm := (K.succ_mem m z).1 (h.f ⟨n,(K.succ_mem _ _).2 (Or.inr rfl)⟩).property
      exact if_pos hh ▸ hm.resolve_right hz'
    · exact if_neg hh ▸ ((K.succ_mem _ _).1 (f0 x).property).resolve_right hh
  let f : {x // E x n} → {x // E x m} := fun x => ⟨if (f0 x).val = m then z else (f0 x).val,hval x⟩
  refine ⟨f,?_,?_⟩
  · intro x y hxy
    have hh := congrArg Subtype.val hxy
    change (if (f0 x).val = m then z else (f0 x).val) = (if (f0 y).val = m then z else (f0 y).val) at hh
    have heq : (f0 x).val = (f0 y).val := by
      by_cases hx : (f0 x).val = m <;> by_cases hy : (f0 y).val = m
      · exact hx.trans hy.symm
      · simp [hx,hy] at hh
        exact False.elim (hz y hh.symm)
      · simp [hx,hy] at hh
        exact False.elim (hz x hh)
      · simpa [hx,hy] using hh
    exact Subtype.ext (congrArg (fun u : {u // E u (K.succ n)} => u.val) (h.injective (Subtype.ext heq)))
  · apply def_congr (def_and (def_mem (.var 0) (.constant n))
      (def_or (def_and (def_rel_apply h.graph (.var 0) (.constant m)) (def_eq (.constant z) (.var 1)))
        (def_and (def_not (def_rel_apply h.graph (.var 0) (.constant m))) h.graph)))
    intro v
    change E (v 0) n ∧ ((h.rel (v 0) m ∧ z = v 1) ∨ (¬h.rel (v 0) m ∧ h.rel (v 0) (v 1))) ↔
      ∃ hx : E (v 0) n, (f ⟨v 0,hx⟩).val = v 1
    by_cases hx : E (v 0) n
    · have hh : ∀ y, h.rel (v 0) y ↔ (f0 ⟨v 0,hx⟩).val = y := by
        intro y
        simp [InternalInjection.rel,f0,(K.succ_mem _ _).2 (Or.inl hx)]
      simp only [hx,true_and,hh]
      change (((f0 ⟨v 0,hx⟩).val = m ∧ z = v 1) ∨ ((f0 ⟨v 0,hx⟩).val ≠ m ∧ (f0 ⟨v 0,hx⟩).val = v 1)) ↔ _
      by_cases h' : (f0 ⟨v 0,hx⟩).val = m <;> simp [f,h',hx]
    · simp [hx]

namespace NatDomain
variable (N : NatDomain K) [Nonempty M]

theorem pigeonhole {n : M} (hn : E n N.w) : ¬ K.HasInj (K.succ n) n := by
  apply N.induction (p := fun n => ¬ K.HasInj (K.succ n) n) _ _ _ n hn
  · apply def_congr (def_not (def_ex (def_and (K.def_succ (.var 0) (.var 1)) (K.def_hasInj (.var 1) (.var 0)))))
    intro v
    simp [Atom.eval,Fin.snoc]
  · intro h
    obtain ⟨h⟩ := (K.hasInj_iff _ _).1 h
    exact K.zero_spec _ (h.f ⟨K.zero,(K.succ_mem _ _).2 (Or.inr rfl)⟩).property
  · intro n hn ih h
    obtain ⟨h⟩ := (K.hasInj_iff _ _).1 h
    exact ih (K.injToCoded (shrink_inj (K := K) h))

theorem finite_inj_surj {n : M} (hn : E n N.w) (h : InternalInjection E n n) :
    Function.Surjective h.f := by
  classical
  by_contra hns
  unfold Function.Surjective at hns
  push_neg at hns
  obtain ⟨y,hy⟩ := hns
  have hne : ∀ z, ¬ h.rel z y.val := by
    rintro z ⟨hz,hh⟩
    exact hy ⟨z,hz⟩ (Subtype.ext hh)
  have h' := K.extend_inj h n y.val (K.no_self n) y.property hne
  have hadj : K.adj n n = K.succ n :=
    K.ext _ _ (fun z => (K.adj_mem _ _ _).trans (K.succ_mem _ _).symm)
  exact N.pigeonhole hn (hadj ▸ K.injToCoded h')

theorem no_inj_reverse {n m : M} (hn : E n N.w) (hm : E m N.w) (hlt : E n m)
    (h : InternalInjection E m n) : False := by
  have hh : ∀ x, E x (K.succ n) → E x m := by
    intro x hx
    rcases (K.succ_mem _ _).1 hx with hx|rfl
    · exact N.transitive_nat hm _ _ hlt hx
    · exact hlt
  exact N.pigeonhole hn (K.injToCoded ((InternalInjection.inclusion hh).trans h))

end NatDomain
end ZFKit
end Untagged
end StrictHomogeneity

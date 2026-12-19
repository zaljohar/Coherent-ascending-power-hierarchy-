import StrictHomogeneity.NonemptyPredication

namespace StrictHomogeneity
namespace Untagged
open DefinableMaps
variable {M : Type} {E : M → M → Prop}

/-- Extend an internal bijection to a pure-definable total map, without
requiring injectivity outside the specified source. -/
noncomputable def extend {a b : M} (h : InternalBijection E a b) (x : M) : M := by
  classical
  exact if hx : E x a then (h.equiv ⟨x,hx⟩).val else x

theorem extend_spec {a b : M} (h : InternalBijection E a b) (x : M)
    (hx : E x a) : extend h x = (h.equiv ⟨x,hx⟩).val := by
  classical
  simp [extend,hx,Atom.eval]

theorem extend_def {a b : M} (h : InternalBijection E a b) :
    DefMap E (extend h) := by
  apply def_congr (def_or h.graph
    (def_and (def_not (def_mem (.var 0) (.constant a))) (def_eq (.var 0) (.var 1))))
  intro v
  classical
  by_cases hx : E (v 0) a
  · simp [extend,hx,Atom.eval]
  · simp [extend,hx,Atom.eval]

/-- An internal Hilbert shift on a subset extends by the identity to a
point-deletion bijection on the whole domain. -/
noncomputable def delete_by_subshift {d e s t zero : M}
    (h : InternalBijection E s t) (hzs : E zero s)
    (hsd : ∀ x, E x s → E x d)
    (ht : ∀ x, E x t ↔ E x s ∧ x ≠ zero)
    (he : ∀ x, E x e ↔ E x d ∧ x ≠ zero) : InternalBijection E d e := by
  classical
  let f : {x // E x d} → {y // E y e} := fun x => ⟨extend h x.val, (he _).2 (by
    by_cases hx : E x.val s
    · have hh := (ht _).1 (h.equiv ⟨x.val,hx⟩).property
      rw [extend_spec h _ hx]
      exact ⟨hsd _ hh.1,hh.2⟩
    · have hne : x.val ≠ zero := fun h => hx (h.symm ▸ hzs)
      simpa [extend,hx] using And.intro x.property hne)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      have hh : extend h x.val = extend h y.val := congrArg Subtype.val hxy
      by_cases hx : E x.val s <;> by_cases hy : E y.val s
      · rw [extend_spec h _ hx,extend_spec h _ hy] at hh
        exact congrArg (fun z : {x // E x s} => z.val) (h.equiv.injective (Subtype.ext hh))
      · have hx' := (ht _).1 (h.equiv ⟨x.val,hx⟩).property
        rw [extend_spec h _ hx] at hh
        have hyy : extend h y.val = y.val := by simp [extend,hy]
        rw [hyy] at hh
        exact False.elim (hy (hh ▸ hx'.1))
      · have hy' := (ht _).1 (h.equiv ⟨y.val,hy⟩).property
        rw [extend_spec h _ hy] at hh
        have hxx : extend h x.val = x.val := by simp [extend,hx]
        rw [hxx] at hh
        exact False.elim (hx (hh.symm ▸ hy'.1))
      · simpa [extend,hx,hy] using hh
    · intro y
      have hy := (he _).1 y.property
      by_cases hys : E y.val s
      · let z := h.equiv.symm ⟨y.val,(ht _).2 ⟨hys,hy.2⟩⟩
        refine ⟨⟨z.val,hsd _ z.property⟩,Subtype.ext ?_⟩
        change extend h z.val = y.val
        rw [extend_spec h _ z.property]
        exact congrArg Subtype.val (h.equiv.apply_symm_apply ⟨y.val,(ht _).2 ⟨hys,hy.2⟩⟩)
      · refine ⟨⟨y.val,hy.1⟩,Subtype.ext ?_⟩
        change extend h y.val = y.val
        simp [extend,hys]
  refine ⟨Equiv.ofBijective f hf,?_⟩
  apply def_congr (def_and (def_mem (.var 0) (.constant d)) (extend_def h))
  intro v
  change E (v 0) d ∧ extend h (v 0) = v 1 ↔
    ∃ hx : E (v 0) d, extend h (v 0) = v 1
  simp

theorem image_on_power (hr : ParamReplacement E) {a b c d : M}
    (h : InternalBijection E a b) (hc : IsPowerSet E c a) (hd : IsPowerSet E d b)
    (x : {x // E x c}) :
    ∃ y : {y // E y d}, ∀ z, E z y.val ↔ ∃ v, E v x.val ∧ h.rel v z := by
  obtain ⟨y,hy⟩ := image_exists hr (extend_def h) x.val
  have hrel (z : M) : E z y ↔ ∃ v, E v x.val ∧ h.rel v z := by
    rw [hy]
    constructor
    · rintro ⟨v,hv,hvz⟩
      have hva := (hc _).1 x.property _ hv
      exact ⟨v,hv,hva,(extend_spec h v hva).symm.trans hvz⟩
    · rintro ⟨v,hv,hva,hvz⟩
      exact ⟨v,hv,(extend_spec h v hva).trans hvz⟩
  refine ⟨⟨y,(hd _).2 ?_⟩,hrel⟩
  intro z hz
  obtain ⟨v,_,hvz⟩ := (hrel z).1 hz
  exact h.rel_right hvz

theorem rel_symm {a b : M} (h : InternalBijection E a b) (x y : M) :
    h.symm.rel y x ↔ h.rel x y := by
  constructor
  · rintro ⟨hy,hxy⟩
    have hx : E x a := hxy ▸ (h.equiv.symm ⟨y,hy⟩).property
    refine ⟨hx,?_⟩
    have hh : h.equiv.symm ⟨y,hy⟩ = ⟨x,hx⟩ := Subtype.ext hxy
    rw [← hh,h.equiv.apply_symm_apply]
  · rintro ⟨hx,hxy⟩
    have hy : E y b := hxy ▸ (h.equiv ⟨x,hx⟩).property
    refine ⟨hy,?_⟩
    have hh : h.equiv ⟨x,hx⟩ = ⟨y,hy⟩ := Subtype.ext hxy
    change ↑(h.equiv.symm ⟨y,hy⟩) = x
    rw [← hh,h.equiv.symm_apply_apply]

/-- Internally definable power lift of any internally definable bijection. -/
noncomputable def internalPowerBijection (he : Extensional E) (hr : ParamReplacement E)
    {a b c d : M} (h : InternalBijection E a b)
    (hc : IsPowerSet E c a) (hd : IsPowerSet E d b) : InternalBijection E c d := by
  classical
  let f : {x // E x c} → {y // E y d} := fun x => Classical.choose (image_on_power hr h hc hd x)
  let g : {y // E y d} → {x // E x c} := fun y => Classical.choose (image_on_power hr h.symm hd hc y)
  have hf (x : {x // E x c}) (z : M) : E z (f x).val ↔ ∃ v, E v x.val ∧ h.rel v z :=
    Classical.choose_spec (image_on_power hr h hc hd x) z
  have hg (y : {y // E y d}) (v : M) : E v (g y).val ↔ ∃ z, E z y.val ∧ h.rel v z := by
    rw [show E v (g y).val ↔ ∃ z, E z y.val ∧ h.symm.rel z v from
      Classical.choose_spec (image_on_power hr h.symm hd hc y) v]
    simp [rel_symm]
  have hleft (x : {x // E x c}) : g (f x) = x := by
    apply Subtype.ext
    apply he
    intro v
    rw [hg]
    constructor
    · rintro ⟨z,hz,hvz⟩
      obtain ⟨w,hw,hwz⟩ := (hf _ _).1 hz
      obtain ⟨hv,hv'⟩ := hvz
      obtain ⟨hwa,hw'⟩ := hwz
      have hEq : h.equiv ⟨v,hv⟩ = h.equiv ⟨w,hwa⟩ := Subtype.ext (hv'.trans hw'.symm)
      have h' : v = w := congrArg Subtype.val (h.equiv.injective hEq)
      rwa [h']
    · intro hv
      have hva := (hc _).1 x.property _ hv
      exact ⟨_,(hf _ _).2 ⟨v,hv,hva,rfl⟩,hva,rfl⟩
  have hright (y : {y // E y d}) : f (g y) = y := by
    apply Subtype.ext
    apply he
    intro z
    rw [hf]
    constructor
    · rintro ⟨v,hv,hvz⟩
      obtain ⟨w,hw,hvw⟩ := (hg _ _).1 hv
      obtain ⟨ha,hz⟩ := hvz
      obtain ⟨ha',hw'⟩ := hvw
      exact (hz.symm.trans hw') ▸ hw
    · intro hz
      have hzb := (hd _).1 y.property _ hz
      let v := h.equiv.symm ⟨z,hzb⟩
      have hvz : h.rel v.val z := ⟨v.property,congrArg Subtype.val (h.equiv.apply_symm_apply ⟨z,hzb⟩)⟩
      exact ⟨v.val,(hg _ _).2 ⟨z,hz,hvz⟩,hvz⟩
  refine ⟨⟨f,g,hleft,hright⟩,?_⟩
  apply def_congr (def_and (def_mem (.var 0) (.constant c))
    (def_all (def_iff (def_mem (.var 2) (.var 1))
      (def_ex (def_and (def_mem (.var 3) (.var 0))
        (def_rel_apply h.graph (.var 3) (.var 2)))))))
  intro v
  change E (v 0) c ∧ (∀ z, E z (v 1) ↔ ∃ w, E w (v 0) ∧ h.rel w z) ↔
    ∃ hx : E (v 0) c, (f ⟨v 0,hx⟩).val = v 1
  constructor
  · rintro ⟨hx,hh⟩
    exact ⟨hx,he _ _ (fun z => (hf _ _).trans (hh z).symm)⟩
  · rintro ⟨hx,hh⟩
    exact ⟨hx,fun z => hh ▸ hf _ _⟩

theorem autoPower (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    {a c : M} (hc : IsPowerSet E c a) : IsPowerSet E (j c) (j a) := by
  intro x
  obtain ⟨x,rfl⟩ := j.surjective x
  rw [hj,hc]
  constructor
  · intro h y hy
    obtain ⟨z,rfl⟩ := j.surjective y
    exact (hj _ _).2 (h _ ((hj _ _).1 hy))
  · intro h y hy
    exact (hj _ _).1 (h _ ((hj _ _).2 hy))

/-- Ordinary power shift lifts once. If the double powerset has an
internal point-deletion bijection, it gives the positive-power seed.
This explicit hypothesis is NOT assumed to follow by definition from
ScottShift. -/
theorem positiveSeed_of_deletion (hp : HasPairs E) (he : Extensional E)
    (hr : ParamReplacement E) (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    {a c d e : M} (hc : IsPowerSet E c a) (hd : IsPowerSet E d c)
    (h : InternalBijection E (j a) c) (he' : PositivePower E e c)
    (del : InternalBijection E d e) (zero : M) (hz : ∀ x, ¬ E x zero) :
    PositiveSeed E j := by
  have h0 : E zero c := (hc _).2 (fun z h => False.elim (hz z h))
  exact ⟨c,e,⟨zero,h0⟩,he',⟨(internalPowerBijection he hr h (autoPower j hj hc) hd).trans del⟩⟩

/-- The exact source bridge that remains to be discharged for a completely
kernel-checked proof from ordinary Boffa-ZF. The assertion refers only to
internal point deletion, not to a hierarchy, coherence, or NF. -/
def DoublePowerDeletion (E : M → M → Prop) (j : M ≃ M) (hp : HasPairs E)
    (cmp : M → M → Prop) : Prop :=
  ∀ κ a c, E a κ → ScottOf hp cmp κ a → IsPowerSet E c a →
    ScottOf hp cmp (j κ) c →
    ∃ d e, IsPowerSet E d c ∧ PositivePower E e c ∧ Nonempty (InternalBijection E d e)

theorem relative_with_deletion (cmp : Fml Empty 2)
    (h : ∃ (M : Type) (_ : Nonempty M) (E : M → M → Prop),
      (∀ φ ∈ ExactZF.ZF, φ.eval E Empty.elim Fin.elim0) ∧
      ∃ (hp : HasPairs E) (j : M ≃ M),
      (∀ x y, E (j x) (j y) ↔ E x y) ∧
      ScottShift hp (fun x y => cmp.eval E Empty.elim ![x,y]) j ∧
      DoublePowerDeletion E j hp (fun x y => cmp.eval E Empty.elim ![x,y])) :
    NontrivialTheory.IsSatisfiable ∧
      ∃ (M : Type) (_ : Nonempty M) (E : M → M → Prop),
        (∀ φ ∈ ExactZF.ZF, φ.eval E Empty.elim Fin.elim0) ∧
        ∃ H : Hierarchy E, NF0Model H.collapsed := by
  obtain ⟨M,hne,E,hZF,hp,j,hj,⟨κ,a,c,ha,hκ,hc,hjκ⟩,hdel⟩ := h
  letI := hne
  have he : Extensional E := by
    simpa [extensionalitySentence,Fml.eval,Atom.eval,Fin.snoc,Extensional] using hZF _ ExactZF.Axiom.ext
  have hpow := (eval_powerSetSentence E).1 (hZF _ ExactZF.Axiom.power)
  have hs := pureSeparation_of_axioms ExactZF.ZF (fun n φ => ExactZF.Axiom.separation n φ) hZF
  have hr := paramReplacement_of_pure (pureReplacement_of_axioms ExactZF.ZFplus
    ExactZF.plus_source.2.2.2.2 (ExactZF.exact_to_plus hZF))
  obtain ⟨zero,hz⟩ := (eval_emptySentence E).1 (hZF _ ExactZF.Axiom.empty)
  obtain ⟨g,hg⟩ := ((hjκ.2 (j a)).1 ((hj _ _).2 ha)).1
  obtain ⟨d,e,hd,he',⟨del⟩⟩ := hdel κ a c ha hκ hc hjκ
  have seed := positiveSeed_of_deletion hp he hr j hj hc hd (codedToInternal hp he hg) he' del zero hz
  obtain ⟨C⟩ := build_chain he hp hpow hs hr hz j hj seed
  have ht := compactness C hZF
  exact ⟨ht,theory_to_NF0 ht⟩

end Untagged
end StrictHomogeneity

#print axioms StrictHomogeneity.Untagged.relative_with_deletion
#print axioms StrictHomogeneity.Untagged.Hierarchy.NF0

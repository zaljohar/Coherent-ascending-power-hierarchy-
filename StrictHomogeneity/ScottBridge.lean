import StrictHomogeneity.CardinalTransport

namespace StrictHomogeneity
namespace DefinableMaps

variable {M : Type} {E : M → M → Prop}

/-- Ordinary internal set-coded bijection, using Kuratowski ordered pairs. -/
def CodedBijection (hp : HasPairs E) (a b g : M) : Prop :=
  (∀ x, E x a → ∃! y, E y b ∧ E (ordered hp x y) g) ∧
  (∀ y, E y b → ∃! x, E x a ∧ E (ordered hp x y) g)

def Equinumerous (hp : HasPairs E) (a b : M) : Prop :=
  ∃ g, CodedBijection hp a b g

noncomputable def codedToInternal (hp : HasPairs E) (he : Extensional E)
    {a b g : M} (h : CodedBijection hp a b g) : InternalBijection E a b := by
  classical
  let f : {x // E x a} → {x // E x b} :=
    fun x => ⟨Classical.choose (h.1 x.val x.property).exists,
      (Classical.choose_spec (h.1 x.val x.property).exists).1⟩
  have hf (x : {x // E x a}) : E (ordered hp x.val (f x).val) g :=
    (Classical.choose_spec (h.1 x.val x.property).exists).2
  have hi : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    obtain ⟨z,hz,hu⟩ := h.2 (f x).val (f x).property
    exact (hu x.val ⟨x.property,hf x⟩).trans
      (hu y.val ⟨y.property,by rw [hxy]; exact hf y⟩).symm
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx,hu⟩ := h.2 y.val y.property
    refine ⟨⟨x,hx.1⟩, Subtype.ext ?_⟩
    obtain ⟨z,hz,hu⟩ := h.1 x hx.1
    exact (hu _ ⟨(f ⟨x,hx.1⟩).property,hf ⟨x,hx.1⟩⟩).trans (hu y.val ⟨y.property,hx.2⟩).symm
  let e := Equiv.ofBijective f ⟨hi,hs⟩
  refine ⟨e, ?_⟩
  apply def_congr (def_and (def_mem (.var 0) (.constant a))
    (def_and (def_mem (.var 1) (.constant b))
      (def_ex (def_and (def_ordered hp he (.var 0) (.var 1) (.var 2))
        (def_mem (.var 2) (.constant g))))))
  intro v
  change E (v 0) a ∧ E (v 1) b ∧ (∃ z, ordered hp (v 0) (v 1) = z ∧ E z g) ↔
    ∃ hx : E (v 0) a, (f ⟨v 0,hx⟩).val = v 1
  constructor
  · rintro ⟨hx,hy,z,rfl,hg⟩
    obtain ⟨w,hw,hu⟩ := h.1 (v 0) hx
    exact ⟨hx,(hu _ ⟨(f ⟨v 0,hx⟩).property,hf ⟨v 0,hx⟩⟩).trans (hu _ ⟨hy,hg⟩).symm⟩
  · rintro ⟨hx,hh⟩
    exact ⟨hx,hh ▸ (f ⟨v 0,hx⟩).property,
      ⟨_,rfl,hh ▸ hf ⟨v 0,hx⟩⟩⟩

/-- The rank-minimal Scott representative class. lowerRank is arbitrary:
the proof does not use any property of rank comparison, so the actual
ZF rank comparison is a permitted instance. Nonemptiness is the usual
Scott-cardinal condition (there is always a least rank in ZF). -/
def ScottOf (hp : HasPairs E) (lowerRank : M → M → Prop) (κ a : M) : Prop :=
  (∃ x, E x κ) ∧ ∀ x, E x κ ↔
    Equinumerous hp x a ∧
      ∀ y, Equinumerous hp y a → ¬ lowerRank y x

/-- Relational reading of j(κ)=2^κ: take a representative a belonging to κ,
and its powerset c; j(κ) is the Scott cardinal of c. -/
def ScottShift (hp : HasPairs E) (lowerRank : M → M → Prop) (j : M ≃ M) : Prop :=
  ∃ κ a c, E a κ ∧ ScottOf hp lowerRank κ a ∧
    IsPowerSet E c a ∧ ScottOf hp lowerRank (j κ) c

/-- No rank-theoretic hypothesis, disjointness, or lift-system premise.
The rank comparison may be instantiated with the ordinary ZF comparison. -/
theorem scott_shift_to_data
    (hp : HasPowerSets E) (he : Extensional E) (hpair : HasPairs E)
    (hr : ParamReplacement E) (hn : ∀ x, ¬ E x x)
    (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (lowerRank : M → M → Prop)
    (h : ScottShift hpair lowerRank j) : Nonempty (BoffaPermutationData E) := by
  obtain ⟨κ,a,c,ha,hκ,hc,hjκ⟩ := h
  have hja : E (j a) (j κ) := (hj _ _).2 ha
  obtain ⟨g,hg⟩ := ((hjκ.2 (j a)).1 hja).1
  exact cardinal_shift_to_data hp he hpair hr hn j hj a c hc
    (codedToInternal hpair he hg)

theorem scott_shift_to_full (S : Set (Fml Empty 0))
    [Nonempty M] (hS : ∀ φ ∈ S, φ.eval E Empty.elim Fin.elim0)
    (hp : HasPowerSets E) (he : Extensional E) (hpair : HasPairs E)
    (hr : ParamReplacement E) (hn : ∀ x, ¬ E x x)
    (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (lowerRank : M → M → Prop)
    (h : ScottShift hpair lowerRank j) : Satisfiable (FullTheory S) := by
  obtain ⟨κ,a,c,ha,hκ,hc,hjκ⟩ := h
  have hja : E (j a) (j κ) := (hj _ _).2 ha
  obtain ⟨g,hg⟩ := ((hjκ.2 (j a)).1 hja).1
  exact cardinal_shift_to_full S hS hp he hpair hr hn j hj a c hc
    (codedToInternal hpair he hg)

end DefinableMaps
end StrictHomogeneity

#print axioms StrictHomogeneity.DefinableMaps.scott_shift_to_full

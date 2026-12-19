import StrictHomogeneity.FinitePowerColor

namespace StrictHomogeneity
namespace Untagged
open DefinableMaps
variable {M : Type} {E : M → M → Prop}
namespace ZFKit
variable (K : ZFKit E) [Nonempty M]
variable (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
include hj

theorem auto_inv : ∀ x y, E (j.symm x) (j.symm y) ↔ E x y := by
  intro x y
  simpa using (hj (j.symm x) (j.symm y)).symm

theorem auto_zero : j K.zero = K.zero := by
  apply K.ext
  intro x
  obtain ⟨u,rfl⟩ := j.surjective x
  rw [hj]
  exact iff_of_false (K.zero_spec _) (K.zero_spec _)

theorem auto_succ (x : M) : j (K.succ x) = K.succ (j x) := by
  apply K.ext
  intro y
  obtain ⟨u,rfl⟩ := j.surjective y
  rw [hj,K.succ_mem,K.succ_mem,hj]
  simp

theorem auto_inductive (a : M) : K.Inductive (j a) ↔ K.Inductive a := by
  constructor
  · intro h
    have hz : E (j K.zero) (j a) := by rw [K.auto_zero j hj]; exact h.1
    refine ⟨(hj _ _).1 hz,?_⟩
    intro x hx
    have h' := h.2 _ ((hj _ _).2 hx)
    rw [← K.auto_succ j hj] at h'
    exact (hj _ _).1 h'
  · intro h
    refine ⟨K.auto_zero j hj ▸ (hj _ _).2 h.1,?_⟩
    intro x hx
    obtain ⟨u,rfl⟩ := j.surjective x
    rw [← K.auto_succ j hj]
    exact (hj _ _).2 (h.2 _ ((hj _ _).1 hx))

theorem auto_equino (a b : M) : Equinumerous K.pair (j a) (j b) ↔ Equinumerous K.pair a b := by
  constructor
  · intro h
    obtain ⟨f⟩ := (K.equino_iff _ _).1 h
    have hh := K.equinoOfInternal (f.auto j.symm (auto_inv j hj))
    simpa using hh
  · intro h
    obtain ⟨f⟩ := (K.equino_iff _ _).1 h
    exact K.equinoOfInternal (f.auto j hj)

theorem auto_powerEdge (a b : M) : K.PowerEdge (j a) (j b) ↔ K.PowerEdge a b := by
  constructor
  · rintro ⟨p,hp,he⟩
    obtain ⟨q,rfl⟩ := j.surjective p
    refine ⟨q,?_,(K.auto_equino j hj _ _).1 he⟩
    have hq := autoPower j.symm (auto_inv j hj) hp
    simpa using hq
  · rintro ⟨p,hp,he⟩
    exact ⟨j p,autoPower j hj hp,(K.auto_equino j hj _ _).2 he⟩

theorem auto_colorOK (n s : M) : K.ColorOK (j n) (j s) ↔ K.ColorOK n s := by
  constructor
  · intro h
    refine ⟨fun x hx => (hj _ _).1 (h.1 _ ((hj _ _).2 hx)),?_⟩
    intro x hx
    rw [← hj x s,h.2 _ ((hj _ _).2 hx)]
    constructor
    · rintro ⟨y,hy,he,hn⟩
      obtain ⟨z,rfl⟩ := j.surjective y
      exact ⟨z,(hj _ _).1 hy,(K.auto_powerEdge j hj _ _).1 he,fun hz => hn ((hj _ _).2 hz)⟩
    · rintro ⟨y,hy,he,hn⟩
      exact ⟨j y,(hj _ _).2 hy,(K.auto_powerEdge j hj _ _).2 he,fun hz => hn ((hj _ _).1 hz)⟩
  · intro h
    refine ⟨?_,?_⟩
    · intro x hx
      obtain ⟨u,rfl⟩ := j.surjective x
      exact (hj _ _).2 (h.1 _ ((hj _ _).1 hx))
    · intro x hx
      obtain ⟨u,rfl⟩ := j.surjective x
      rw [hj, h.2 _ ((hj _ _).1 hx)]
      constructor
      · rintro ⟨y,hy,he,hn⟩
        exact ⟨j y,(hj _ _).2 hy,(K.auto_powerEdge j hj _ _).2 he,fun hz => hn ((hj _ _).1 hz)⟩
      · rintro ⟨y,hy,he,hn⟩
        obtain ⟨z,rfl⟩ := j.surjective y
        exact ⟨z,(hj _ _).1 hy,(K.auto_powerEdge j hj _ _).1 he,fun hz => hn ((hj _ _).2 hz)⟩

theorem auto_color (n : M) : K.Color (j n) ↔ K.Color n := by
  constructor
  · rintro ⟨s,hs,hm⟩
    obtain ⟨t,rfl⟩ := j.surjective s
    rw [← K.auto_succ j hj] at hs
    exact ⟨t,(K.auto_colorOK j hj _ _).1 hs,(hj _ _).1 hm⟩
  · rintro ⟨s,hs,hm⟩
    refine ⟨j s,?_,(hj _ _).2 hm⟩
    rw [← K.auto_succ j hj]
    exact (K.auto_colorOK j hj _ _).2 hs

namespace NatDomain
variable {K} (N : NatDomain K) [Nonempty M]

theorem auto_mem {x : M} (hx : E x N.w) : E (j x) N.w := by
  apply (N.spec _).2
  intro a ha
  obtain ⟨b,rfl⟩ := j.surjective a
  exact (hj _ _).2 ((N.spec _).1 hx b ((K.auto_inductive j hj _).1 ha))

/-- Boffa's full power shift cannot hold on a set equinumerous with an
internal natural ordinal. The proof is the definable predecessor
two-color, valid in every model of ZF, including nonstandard ones. -/
theorem boffa_not_finite {a c : M} (hc : IsPowerSet E c a) (shift : InternalBijection E (j a) c) :
    ∀ n, E n N.w → ¬ Equinumerous K.pair n a := by
  intro n hn he
  obtain ⟨h⟩ := (K.equino_iff _ _).1 he
  obtain ⟨p,hp⟩ := K.power n
  let f := internalPowerBijection K.ext K.rep h hp hc
  let g := (h.auto j hj).trans shift
  have edge : K.PowerEdge n (j n) := ⟨p,hp,K.equinoOfInternal (f.trans g.symm)⟩
  have hflip := N.color_flips hn (N.auto_mem j hj hn) edge
  have hsame := K.auto_color j hj n
  tauto

end NatDomain
end ZFKit
end Untagged
end StrictHomogeneity

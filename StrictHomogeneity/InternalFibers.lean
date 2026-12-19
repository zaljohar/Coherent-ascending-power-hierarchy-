import StrictHomogeneity.FiniteBoffa

namespace StrictHomogeneity
namespace Untagged
open DefinableMaps
variable {M : Type} {E : M → M → Prop}
namespace ZFKit
variable (K : ZFKit E) [Nonempty M]

/-- A definable injection restricts to an internal bijection onto its
internal image. -/
theorem inj_image {a b : M} (h : InternalInjection E a b) :
    ∃ u, (∀ x, E x u → E x b) ∧ Equinumerous K.pair a u := by
  have hd : Def E (fun v : Fin 1 → M => ∃ x, h.rel x (v 0)) := by
    apply def_congr (def_ex (def_rel_apply h.graph (.var 1) (.var 0)))
    intro v
    rfl
  obtain ⟨u,hu⟩ := separate_def K.sep (p := fun y => ∃ x, h.rel x y) hd b
  have hu' (y : M) : E y u ↔ ∃ x, h.rel x y := by
    rw [hu]; exact ⟨And.right,fun ⟨x,hx⟩ => ⟨h.right hx,x,hx⟩⟩
  let f : {x // E x a} → {y // E y u} := fun x =>
    ⟨(h.f x).val,(hu' _).2 ⟨x.val,x.property,rfl⟩⟩
  have hi : Function.Injective f := by
    intro x y hxy
    exact h.injective (Subtype.ext (congrArg (fun z : {y // E y u} => z.val) hxy))
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx,hxy⟩ := (hu' _).1 y.property
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  have hbi : InternalBijection E a u := ⟨Equiv.ofBijective f ⟨hi,hs⟩,h.graph⟩
  exact ⟨u,fun x hx => ((hu x).1 hx).1,K.equinoOfInternal hbi⟩

namespace NatDomain
variable {K} (N : NatDomain K) [Nonempty M]

theorem inj_into_infinite {a : M} (hinf : ∀ n, E n N.w → ¬ Equinumerous K.pair n a) :
    ∀ n, E n N.w → K.HasInj n a := by
  classical
  apply N.induction (p := fun n => K.HasInj n a) (K.def_hasInj (.var 0) (.constant a)) _ _
  · exact K.injToCoded (InternalInjection.inclusion (fun x hx => False.elim (K.zero_spec x hx)))
  · intro n hn hi
    obtain ⟨h⟩ := (K.hasInj_iff _ _).1 hi
    have hns : ¬ Function.Surjective h.f := fun hs => hinf _ hn (K.equinoOfInternal (h.toBijection hs))
    unfold Function.Surjective at hns
    push_neg at hns
    obtain ⟨y,hy⟩ := hns
    have hy' : ∀ x, ¬ h.rel x y.val := by
      rintro x ⟨hx,hh⟩
      exact hy ⟨x,hx⟩ (Subtype.ext hh)
    have h' := K.extend_inj h n y.val (K.no_self n) y.property hy'
    have he : K.adj n n = K.succ n := K.ext _ _ (fun z => (K.adj_mem _ _ _).trans (K.succ_mem _ _).symm)
    exact he ▸ K.injToCoded h'

theorem equino_nat_unique {n m u : M} (hn : E n N.w) (hm : E m N.w)
    (h1 : Equinumerous K.pair n u) (h2 : Equinumerous K.pair m u) : n = m := by
  obtain ⟨b1⟩ := (K.equino_iff _ _).1 h1
  obtain ⟨b2⟩ := (K.equino_iff _ _).1 h2
  rcases N.trichotomy hn hm with h|h|h
  · exact h
  · exact False.elim (N.no_inj_reverse hn hm h (InternalInjection.ofBijection (b2.trans b1.symm)))
  · exact False.elim (N.no_inj_reverse hm hn h (InternalInjection.ofBijection (b1.trans b2.symm)))

end NatDomain

def Fiber (c n s : M) : Prop := ∀ x, E x s ↔ E x c ∧ Equinumerous K.pair n x

theorem def_fiber {n} (c a b : Atom M n) :
    Def E (fun v => K.Fiber (c.eval id v) (a.eval id v) (b.eval id v)) := by
  apply def_congr (def_all (def_iff (def_mem (.var (Fin.last n)) (b.rename Fin.castSucc))
    (def_and (def_mem (.var (Fin.last n)) (c.rename Fin.castSucc))
      (K.def_equino (a.rename Fin.castSucc) (.var (Fin.last n))))))
  intro v
  have hv (x : M) : Fin.snoc v x ∘ Fin.castSucc = v := by funext i; simp
  simp [Fiber,Atom.eval_rename,hv,show ∀ x : M, (Atom.var (Fin.last n) : Atom M (n+1)).eval id (Fin.snoc v x) = x from fun x => by simp [Atom.eval]]

theorem fiber_exists (c n : M) : ∃ s, K.Fiber c n s := by
  exact separate_def K.sep (p := fun x => Equinumerous K.pair n x) (K.def_equino (.constant n) (.var 0)) c

theorem fiber_unique {c n s t : M} (hs : K.Fiber c n s) (ht : K.Fiber c n t) : s = t :=
  K.ext _ _ (fun x => (hs x).trans (ht x).symm)

noncomputable def fiber (c n : M) : M := Classical.choose (K.fiber_exists c n)

theorem fiber_spec (c n : M) : K.Fiber c n (K.fiber c n) :=
  Classical.choose_spec (K.fiber_exists c n)

namespace NatDomain
variable {K} (N : NatDomain K) [Nonempty M]
variable {a c d : M} (hc : IsPowerSet E c a) (hd : IsPowerSet E d c)
variable (hinf : ∀ n, E n N.w → ¬ Equinumerous K.pair n a)
include hc hinf

theorem fiber_has_member {n : M} (hn : E n N.w) : ∃ u, E u (K.fiber c n) := by
  obtain ⟨f⟩ := (K.hasInj_iff _ _).1 (N.inj_into_infinite hinf n hn)
  obtain ⟨u,hu,he⟩ := K.inj_image f
  exact ⟨u,(K.fiber_spec c n u).2 ⟨(hc u).2 hu,he⟩⟩

theorem fiber_ne_zero {n : M} (hn : E n N.w) : K.fiber c n ≠ K.zero := by
  obtain ⟨u,hu⟩ := N.fiber_has_member hc hinf hn
  intro h
  exact K.zero_spec u (h ▸ hu)

theorem fiber_injective {n m : M} (hn : E n N.w) (hm : E m N.w)
    (h : K.fiber c n = K.fiber c m) : n = m := by
  obtain ⟨u,hu⟩ := N.fiber_has_member hc hinf hn
  have h1 := ((K.fiber_spec c n u).1 hu).2
  have h2 := ((K.fiber_spec c m u).1 (h ▸ hu)).2
  exact N.equino_nat_unique hn hm h1 h2

include hd
/-- The explicit two-sided Hilbert shift on {empty} plus the pure
cardinality fibers, whose internal set is obtained by Separation. -/
theorem fiber_subshift :
    ∃ s t, E K.zero s ∧ (∀ x, E x s → E x d) ∧
      (∀ x, E x t ↔ E x s ∧ x ≠ K.zero) ∧ Nonempty (InternalBijection E s t) := by
  classical
  have h0d : E K.zero d := (hd _).2 (fun z hz => False.elim (K.zero_spec z hz))
  have hfd (n : M) : E (K.fiber c n) d := (hd _).2 (fun z hz => ((K.fiber_spec _ _ _).1 hz).1)
  have hdef : Def E (fun v : Fin 1 → M => v 0 = K.zero ∨ ∃ n, E n N.w ∧ K.Fiber c n (v 0)) := by
    apply def_congr (def_or (def_eq (.var 0) (.constant K.zero))
      (def_ex (def_and (def_mem (.var 1) (.constant N.w)) (K.def_fiber (.constant c) (.var 1) (.var 0)))))
    intro v
    rfl
  obtain ⟨s,hs'⟩ := separate_def K.sep (p := fun x => x = K.zero ∨ ∃ n, E n N.w ∧ K.Fiber c n x) hdef d
  have hs (x : M) : E x s ↔ x = K.zero ∨ ∃ n, E n N.w ∧ x = K.fiber c n := by
    rw [hs']
    constructor
    · rintro ⟨_,rfl|⟨n,hn,hf⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨n,hn,K.fiber_unique hf (K.fiber_spec c n)⟩
    · rintro (rfl|⟨n,hn,rfl⟩)
      · exact ⟨h0d,Or.inl rfl⟩
      · exact ⟨hfd n,Or.inr ⟨n,hn,K.fiber_spec c n⟩⟩
  obtain ⟨t,ht⟩ := separate_def K.sep (p := fun x => x ≠ K.zero) (def_not (def_eq (.var 0) (.constant K.zero))) s
  let R : M → M → Prop := fun x y =>
    (x = K.zero ∧ y = K.fiber c K.zero) ∨
      ∃ n, E n N.w ∧ x = K.fiber c n ∧ y = K.fiber c (K.succ n)
  have hR : DefRel E R := by
    apply def_congr (def_or (def_and (def_eq (.var 0) (.constant K.zero))
      (K.def_fiber (.constant c) (.constant K.zero) (.var 1)))
      (def_ex (def_ex (def_and (def_mem (.var 2) (.constant N.w))
        (def_and (K.def_succ (.var 2) (.var 3))
          (def_and (K.def_fiber (.constant c) (.var 2) (.var 0))
            (K.def_fiber (.constant c) (.var 3) (.var 1))))))))
    intro v
    change ((v 0 = K.zero ∧ K.Fiber c K.zero (v 1)) ∨
      ∃ n m, E n N.w ∧ K.succ n = m ∧ K.Fiber c n (v 0) ∧ K.Fiber c m (v 1)) ↔ R (v 0) (v 1)
    have hiff (n x : M) : K.Fiber c n x ↔ x = K.fiber c n :=
      ⟨fun h => K.fiber_unique h (K.fiber_spec _ _),fun h => h.symm ▸ K.fiber_spec _ _⟩
    simp [R,hiff]
  have htotal (x : M) (hx : E x s) : ∃! y, E y t ∧ R x y := by
    rcases (hs _).1 hx with rfl|⟨n,hn,rfl⟩
    · refine ⟨K.fiber c K.zero,⟨(ht _).2 ⟨(hs _).2 (Or.inr ⟨K.zero,N.zero_mem,rfl⟩),N.fiber_ne_zero hc hinf N.zero_mem⟩,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
      rintro y ⟨hy,h1|⟨n,hn,he,_⟩⟩
      · exact h1.2
      · exact False.elim (N.fiber_ne_zero hc hinf hn he.symm)
    · have hsn := N.succ_closed hn
      refine ⟨K.fiber c (K.succ n),⟨(ht _).2 ⟨(hs _).2 (Or.inr ⟨K.succ n,hsn,rfl⟩),N.fiber_ne_zero hc hinf hsn⟩,
        Or.inr ⟨n,hn,rfl,rfl⟩⟩,?_⟩
      rintro y ⟨hy,⟨h1,_⟩|⟨m,hm,h1,h2⟩⟩
      · exact False.elim (N.fiber_ne_zero hc hinf hn h1)
      · have hh := N.fiber_injective hc hinf hn hm h1
        simpa [hh] using h2
  have hinj (x y z : M) (hx : E x s) (hy : E y s) (hr : R x z) (hr' : R y z) : x = y := by
    rcases hr with ⟨rfl,hz⟩|⟨n,hn,rfl,hz⟩ <;> rcases hr' with ⟨rfl,hz'⟩|⟨m,hm,rfl,hz'⟩
    · rfl
    · exact False.elim (K.succ_ne_zero m (N.fiber_injective hc hinf (N.succ_closed hm) N.zero_mem (hz'.symm.trans hz)))
    · exact False.elim (K.succ_ne_zero n (N.fiber_injective hc hinf (N.succ_closed hn) N.zero_mem (hz.symm.trans hz')))
    · have hh := K.succ_injective (N.fiber_injective hc hinf (N.succ_closed hn) (N.succ_closed hm) (hz.symm.trans hz'))
      rw [hh]
  have hsurj (y : M) (hy : E y t) : ∃ x, E x s ∧ R x y := by
    rcases (hs _).1 ((ht _).1 hy).1 with rfl|⟨n,hn,rfl⟩
    · exact False.elim (((ht _).1 hy).2 rfl)
    · rcases N.cases_nat hn with rfl|⟨m,hm,rfl⟩
      · exact ⟨K.zero,(hs _).2 (Or.inl rfl),Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨K.fiber c m,(hs _).2 (Or.inr ⟨m,hm,rfl⟩),Or.inr ⟨m,hm,rfl,rfl⟩⟩
  obtain ⟨g,hg⟩ := K.graph_set hR s t
  have hbij : CodedBijection K.pair s t g := by
    constructor
    · intro x hx
      obtain ⟨y,hy,hu⟩ := htotal x hx
      exact ⟨y,⟨hy.1,(hg _ _).2 ⟨hx,hy.1,hy.2⟩⟩,
        fun z hz => hu z ⟨hz.1,((hg _ _).1 hz.2).2.2⟩⟩
    · intro y hy
      obtain ⟨x,hx,hr⟩ := hsurj y hy
      exact ⟨x,⟨hx,(hg _ _).2 ⟨hx,hy,hr⟩⟩,
        fun z hz => hinj z x y hz.1 hx ((hg _ _).1 hz.2).2.2 hr⟩
  exact ⟨s,t,(hs _).2 (Or.inl rfl),fun x hx => ((hs' x).1 hx).1,ht,⟨codedToInternal K.pair K.ext hbij⟩⟩

end NatDomain
end ZFKit
end Untagged
end StrictHomogeneity

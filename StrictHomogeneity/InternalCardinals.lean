import StrictHomogeneity.InternalOmega

namespace StrictHomogeneity
namespace Untagged
open DefinableMaps
variable {M : Type} {E : M → M → Prop}

structure InternalInjection (E : M → M → Prop) (a b : M) where
  f : {x // E x a} → {x // E x b}
  injective : Function.Injective f
  graph : DefRel E (fun x y => ∃ hx : E x a, (f ⟨x,hx⟩).val = y)

namespace InternalInjection
variable {a b c : M}
def rel (h : InternalInjection E a b) (x y : M) : Prop :=
  ∃ hx : E x a, (h.f ⟨x,hx⟩).val = y

theorem right (h : InternalInjection E a b) {x y} (hh : h.rel x y) : E y b := by
  obtain ⟨hx,rfl⟩ := hh; exact (h.f ⟨x,hx⟩).property

noncomputable def ofBijection (h : InternalBijection E a b) : InternalInjection E a b :=
  ⟨h.equiv,h.equiv.injective,h.graph⟩

noncomputable def toBijection (h : InternalInjection E a b) (hs : Function.Surjective h.f) :
    InternalBijection E a b := ⟨Equiv.ofBijective h.f ⟨h.injective,hs⟩,h.graph⟩

def inclusion (h : ∀ x, E x a → E x b) : InternalInjection E a b where
  f x := ⟨x.val,h _ x.property⟩
  injective x y e := Subtype.ext (congrArg (fun z : {x // E x b} => z.val) e)
  graph := by
    apply def_congr (def_and (def_mem (.var 0) (.constant a)) (def_eq (.var 0) (.var 1)))
    intro v
    change E (v 0) a ∧ v 0 = v 1 ↔ ∃ hx : E (v 0) a, v 0 = v 1
    simp

def trans (h : InternalInjection E a b) (g : InternalInjection E b c) : InternalInjection E a c where
  f := g.f ∘ h.f
  injective := g.injective.comp h.injective
  graph := by
    apply def_congr (def_ex (def_and (def_rel_apply h.graph (.var 0) (.var 2))
      (def_rel_apply g.graph (.var 2) (.var 1))))
    intro v
    change (∃ z, h.rel (v 0) z ∧ g.rel z (v 1)) ↔
      ∃ hx : E (v 0) a, (g.f (h.f ⟨v 0,hx⟩)).val = v 1
    constructor
    · rintro ⟨z,⟨hx,rfl⟩,⟨hy,hh⟩⟩
      exact ⟨hx,hh⟩
    · rintro ⟨hx,hh⟩
      exact ⟨_,⟨hx,rfl⟩,⟨_,hh⟩⟩
end InternalInjection

namespace ZFKit
variable (K : ZFKit E)

noncomputable def adj (a x : M) : M := Classical.choose (K.union (DefinableMaps.pair K.pair a (sing K.pair x)))

theorem adj_mem (a x y : M) : E y (K.adj a x) ↔ E y a ∨ y = x := by
  have hh := Classical.choose_spec (K.union (DefinableMaps.pair K.pair a (sing K.pair x))) y
  unfold adj
  rw [hh]
  constructor
  · rintro ⟨z,hz,hy⟩
    rcases (pair_mem K.pair _ _ _).1 hz with h|h
    · exact Or.inl (h ▸ hy)
    · exact Or.inr ((sing_mem K.pair x y).1 (h ▸ hy))
  · rintro (h|h)
    · exact ⟨a,(pair_mem K.pair _ _ _).2 (Or.inl rfl),h⟩
    · subst y
      exact ⟨sing K.pair x,(pair_mem K.pair _ _ _).2 (Or.inr rfl),(sing_mem K.pair _ _).2 rfl⟩

/-- A set-coded graph for any pure definable binary relation restricted to two sets. -/
theorem graph_set [Nonempty M] {R : M → M → Prop} (hR : DefRel E R) (a b : M) :
    ∃ g, ∀ x y, E (ordered K.pair x y) g ↔ E x a ∧ E y b ∧ R x y := by
  obtain ⟨u,hu⟩ := K.union (DefinableMaps.pair K.pair a b)
  obtain ⟨p,hp⟩ := K.power u
  obtain ⟨q,hq⟩ := K.power p
  have hcontain (x y : M) (hx : E x a) (hy : E y b) : E (ordered K.pair x y) q := by
    have hxu : E x u := (hu _).2 ⟨a,(pair_mem K.pair _ _ _).2 (Or.inl rfl),hx⟩
    have hyu : E y u := (hu _).2 ⟨b,(pair_mem K.pair _ _ _).2 (Or.inr rfl),hy⟩
    apply (hq _).2
    intro z hz
    rcases (pair_mem K.pair _ _ _).1 hz with h|h
    · rw [h]
      exact (hp _).2 (fun v hv => (sing_mem K.pair x v).1 hv ▸ hxu)
    · rw [h]
      apply (hp _).2
      intro v hv
      rcases (pair_mem K.pair _ _ _).1 hv with rfl|rfl <;> assumption
  have hdef : Def E (fun v : Fin 1 → M => ∃ x y, E x a ∧ E y b ∧ R x y ∧ ordered K.pair x y = v 0) := by
    apply def_congr (def_ex (def_ex (def_and (def_mem (.var 1) (.constant a))
      (def_and (def_mem (.var 2) (.constant b))
        (def_and (def_rel_apply hR (.var 1) (.var 2))
          (def_ordered K.pair K.ext (.var 1) (.var 2) (.var 0)))))))
    intro v
    simp [Atom.eval,Fin.snoc]
  obtain ⟨g,hg⟩ := separate_def K.sep
    (p := fun z => ∃ x y, E x a ∧ E y b ∧ R x y ∧ ordered K.pair x y = z) hdef q
  refine ⟨g,fun x y => ?_⟩
  rw [hg]
  constructor
  · rintro ⟨_,u,v,hu,hv,hr,he⟩
    have heq := ordered_injective K.pair (a₁ := (u,v)) (a₂ := (x,y)) he
    have h1 : u = x := congrArg Prod.fst heq
    have h2 : v = y := congrArg Prod.snd heq
    subst u; subst v
    exact ⟨hu,hv,hr⟩
  · rintro ⟨hx,hy,hr⟩
    exact ⟨hcontain x y hx hy,x,y,hx,hy,hr,rfl⟩

/-- A coded injection allows irrelevant extra pairs outside the two sets. -/
def CodedInj (a b g : M) : Prop :=
  (∀ x, E x a → ∃! y, E y b ∧ E (ordered K.pair x y) g) ∧
  (∀ x y z, E x a → E y a → E z b →
    E (ordered K.pair x z) g → E (ordered K.pair y z) g → x = y)

def HasInj (a b : M) : Prop := ∃ g, K.CodedInj a b g

theorem def_edge {n} (a b g : Atom M n) :
    Def E (fun v => E (ordered K.pair (a.eval id v) (b.eval id v)) (g.eval id v)) := by
  apply def_congr (def_ex (def_and (def_ordered K.pair K.ext (a.rename Fin.castSucc)
    (b.rename Fin.castSucc) (.var (Fin.last n))) (def_mem (.var (Fin.last n)) (g.rename Fin.castSucc))))
  intro v
  have hv (x : M) : Fin.snoc v x ∘ Fin.castSucc = v := by funext i; simp
  simp [Atom.eval_rename,hv,show ∀ x : M, (Atom.var (Fin.last n) : Atom M (n+1)).eval id (Fin.snoc v x) = x from fun x => by simp [Atom.eval]]

theorem def_codedInj : Def E (fun v : Fin 3 → M => K.CodedInj (v 0) (v 1) (v 2)) := by
  apply def_congr (def_and
    (def_all (def_imp (def_mem (.var 3) (.var 0))
      (def_ex (def_and (def_and (def_mem (.var 4) (.var 1)) (K.def_edge (.var 3) (.var 4) (.var 2)))
        (def_all (def_imp (def_and (def_mem (.var 5) (.var 1)) (K.def_edge (.var 3) (.var 5) (.var 2)))
          (def_eq (.var 5) (.var 4))))))))
    (def_all (def_all (def_all (def_imp (def_mem (.var 3) (.var 0))
      (def_imp (def_mem (.var 4) (.var 0)) (def_imp (def_mem (.var 5) (.var 1))
        (def_imp (K.def_edge (.var 3) (.var 5) (.var 2))
          (def_imp (K.def_edge (.var 4) (.var 5) (.var 2)) (def_eq (.var 3) (.var 4)))))))))))
  intro v
  unfold CodedInj ExistsUnique
  rfl

theorem def_hasInj {n} (a b : Atom M n) :
    Def E (fun v => K.HasInj (a.eval id v) (b.eval id v)) := by
  apply def_congr (def_ex (def_subst K.def_codedInj ![a.rename Fin.castSucc,b.rename Fin.castSucc,.var (Fin.last n)]))
  intro v
  have hv (x : M) : Fin.snoc v x ∘ Fin.castSucc = v := by funext i; simp
  simp [HasInj,Atom.eval_rename,hv,show ∀ x : M, (Atom.var (Fin.last n) : Atom M (n+1)).eval id (Fin.snoc v x) = x from fun x => by simp [Atom.eval]]

noncomputable def injOfCoded {a b g : M} (h : K.CodedInj a b g) : InternalInjection E a b := by
  classical
  let f : {x // E x a} → {y // E y b} := fun x => ⟨Classical.choose (h.1 x.val x.property).exists,
    (Classical.choose_spec (h.1 x.val x.property).exists).1⟩
  have hf (x : {x // E x a}) : E (ordered K.pair x.val (f x).val) g :=
    (Classical.choose_spec (h.1 x.val x.property).exists).2
  refine ⟨f,?_,?_⟩
  · intro x y hh
    apply Subtype.ext
    exact h.2 x.val y.val (f x).val x.property y.property (f x).property (hf x) (by rw [hh]; exact hf y)
  · apply def_congr (def_and (def_mem (.var 0) (.constant a))
      (def_and (def_mem (.var 1) (.constant b)) (K.def_edge (.var 0) (.var 1) (.constant g))))
    intro v
    change E (v 0) a ∧ E (v 1) b ∧ E (ordered K.pair (v 0) (v 1)) g ↔
      ∃ hx : E (v 0) a, (f ⟨v 0,hx⟩).val = v 1
    constructor
    · rintro ⟨hx,hy,hg⟩
      obtain ⟨z,hz,hu⟩ := h.1 (v 0) hx
      exact ⟨hx,(hu _ ⟨(f ⟨v 0,hx⟩).property,hf ⟨v 0,hx⟩⟩).trans (hu _ ⟨hy,hg⟩).symm⟩
    · rintro ⟨hx,hh⟩
      exact ⟨hx,hh ▸ (f ⟨v 0,hx⟩).property,hh ▸ hf ⟨v 0,hx⟩⟩

theorem injToCoded [Nonempty M] {a b : M} (h : InternalInjection E a b) :
    K.HasInj a b := by
  obtain ⟨g,hg⟩ := K.graph_set h.graph a b
  refine ⟨g,?_,?_⟩
  · intro x hx
    refine ⟨(h.f ⟨x,hx⟩).val,⟨(h.f ⟨x,hx⟩).property,(hg _ _).2 ⟨hx,(h.f ⟨x,hx⟩).property,hx,rfl⟩⟩,?_⟩
    intro y hy
    obtain ⟨_,_,h',h''⟩ := (hg _ _).1 hy.2
    exact h''.symm
  · intro x y z hx hy hz h1 h2
    obtain ⟨_,_,h1',h1''⟩ := (hg _ _).1 h1
    obtain ⟨_,_,h2',h2''⟩ := (hg _ _).1 h2
    exact congrArg (fun v : {x // E x a} => v.val) (h.injective (Subtype.ext (h1''.trans h2''.symm)))

theorem hasInj_iff [Nonempty M] (a b : M) : K.HasInj a b ↔ Nonempty (InternalInjection E a b) :=
  ⟨fun ⟨g,hg⟩ => ⟨K.injOfCoded hg⟩,fun ⟨h⟩ => K.injToCoded h⟩

/-- Extension by one new domain point and a new value outside the old range. -/
noncomputable def extend_inj {a b : M} (h : InternalInjection E a b)
    (x y : M) (hx : ¬ E x a) (hy : E y b) (hy' : ∀ z, ¬ h.rel z y) : InternalInjection E (K.adj a x) b := by
  classical
  let f : {u // E u (K.adj a x)} → {v // E v b} := fun u =>
    if H : E u.val a then h.f ⟨u.val,H⟩ else ⟨y,hy⟩
  refine ⟨f,?_,?_⟩
  · intro u v huv
    apply Subtype.ext
    by_cases hu : E u.val a <;> by_cases hv : E v.val a
    · have hh : h.f ⟨u.val,hu⟩ = h.f ⟨v.val,hv⟩ := by simpa [f,hu,hv] using huv
      exact congrArg (fun z : {x // E x a} => z.val) (h.injective hh)
    · have hh : h.f ⟨u.val,hu⟩ = ⟨y,hy⟩ := by simpa [f,hu,hv] using huv
      exact False.elim (hy' _ ⟨hu,congrArg Subtype.val hh⟩)
    · have hh : ⟨y,hy⟩ = h.f ⟨v.val,hv⟩ := by simpa [f,hu,hv] using huv
      exact False.elim (hy' _ ⟨hv,congrArg Subtype.val hh.symm⟩)
    · exact (((K.adj_mem _ _ _).1 u.property).resolve_left hu).trans
        (((K.adj_mem _ _ _).1 v.property).resolve_left hv).symm
  · apply def_congr (def_or h.graph (def_and (def_eq (.var 0) (.constant x)) (def_eq (.var 1) (.constant y))))
    intro v
    change h.rel (v 0) (v 1) ∨ (v 0 = x ∧ v 1 = y) ↔
      ∃ hv : E (v 0) (K.adj a x), (f ⟨v 0,hv⟩).val = v 1
    by_cases hh : E (v 0) a
    · have hne : v 0 ≠ x := fun he => hx (he ▸ hh)
      have ha : E (v 0) (K.adj a x) := (K.adj_mem _ _ _).2 (Or.inl hh)
      simp [InternalInjection.rel,f,hh,hne,ha]
    · simp [InternalInjection.rel,f,hh,K.adj_mem,eq_comm]

end ZFKit
end Untagged
end StrictHomogeneity

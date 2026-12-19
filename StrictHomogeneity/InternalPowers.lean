import StrictHomogeneity.InternalFinite

namespace StrictHomogeneity
namespace Untagged
open DefinableMaps
variable {M : Type} {E : M → M → Prop}
namespace ZFKit
variable (K : ZFKit E) [Nonempty M]
include K

theorem def_codedBij : Def E (fun v : Fin 3 → M => CodedBijection K.pair (v 0) (v 1) (v 2)) := by
  apply def_congr (def_and
    (def_all (def_imp (def_mem (.var 3) (.var 0))
      (def_ex (def_and (def_and (def_mem (.var 4) (.var 1)) (K.def_edge (.var 3) (.var 4) (.var 2)))
        (def_all (def_imp (def_and (def_mem (.var 5) (.var 1)) (K.def_edge (.var 3) (.var 5) (.var 2)))
          (def_eq (.var 5) (.var 4))))))))
    (def_all (def_imp (def_mem (.var 3) (.var 1))
      (def_ex (def_and (def_and (def_mem (.var 4) (.var 0)) (K.def_edge (.var 4) (.var 3) (.var 2)))
        (def_all (def_imp (def_and (def_mem (.var 5) (.var 0)) (K.def_edge (.var 5) (.var 3) (.var 2)))
          (def_eq (.var 5) (.var 4)))))))))
  intro v
  unfold CodedBijection ExistsUnique
  rfl

theorem def_equino {n} (a b : Atom M n) :
    Def E (fun v => Equinumerous K.pair (a.eval id v) (b.eval id v)) := by
  apply def_congr (def_ex (def_subst K.def_codedBij ![a.rename Fin.castSucc,b.rename Fin.castSucc,.var (Fin.last n)]))
  intro v
  have hv (x : M) : Fin.snoc v x ∘ Fin.castSucc = v := by funext i; simp
  simp [Equinumerous,Atom.eval_rename,hv,show ∀ x : M, (Atom.var (Fin.last n) : Atom M (n+1)).eval id (Fin.snoc v x) = x from fun x => by simp [Atom.eval]]

theorem equinoOfInternal {a b : M} (h : InternalBijection E a b) : Equinumerous K.pair a b := by
  obtain ⟨g,hg⟩ := K.graph_set h.graph a b
  refine ⟨g,?_,?_⟩
  · intro x hx
    refine ⟨(h.equiv ⟨x,hx⟩).val,⟨(h.equiv ⟨x,hx⟩).property,(hg _ _).2 ⟨hx,(h.equiv ⟨x,hx⟩).property,hx,rfl⟩⟩,?_⟩
    intro y hy
    obtain ⟨_,_,h',h''⟩ := (hg _ _).1 hy.2
    exact h''.symm
  · intro y hy
    let x := h.equiv.symm ⟨y,hy⟩
    have hx : (h.equiv x).val = y := congrArg Subtype.val (h.equiv.apply_symm_apply ⟨y,hy⟩)
    refine ⟨x.val,⟨x.property,(hg _ _).2 ⟨x.property,hy,x.property,hx⟩⟩,?_⟩
    intro u hu
    obtain ⟨_,_,hu',hu''⟩ := (hg _ _).1 hu.2
    exact congrArg (fun z : {z // E z a} => z.val) (h.equiv.injective (Subtype.ext (hu''.trans hx.symm)))

theorem equino_iff (a b : M) : Equinumerous K.pair a b ↔ Nonempty (InternalBijection E a b) :=
  ⟨fun ⟨g,hg⟩ => ⟨codedToInternal K.pair K.ext hg⟩,fun ⟨h⟩ => K.equinoOfInternal h⟩

theorem def_power {n} (a b : Atom M n) :
    Def E (fun v => IsPowerSet E (b.eval id v) (a.eval id v)) := by
  apply def_congr (def_all (def_iff (def_mem (.var (Fin.last n)) (b.rename Fin.castSucc))
    (def_all (def_imp (def_mem (.var (Fin.last (n+1))) (.var (Fin.last n).castSucc))
      (def_mem (.var (Fin.last (n+1))) ((a.rename Fin.castSucc).rename Fin.castSucc))))))
  intro v
  have hv (x : M) : Fin.snoc v x ∘ Fin.castSucc = v := by funext i; simp
  have hv2 (x y : M) : (Fin.snoc (Fin.snoc v x) y ∘ Fin.castSucc) ∘ Fin.castSucc = v := by funext i; simp
  simp only [IsPowerSet,Atom.eval_rename,hv,hv2]
  simp only [show ∀ x : M, (Atom.var (Fin.last n) : Atom M (n+1)).eval id (Fin.snoc v x) = x from fun x => by simp [Atom.eval],
    show ∀ x y : M, (Atom.var (Fin.last n).castSucc : Atom M (n+2)).eval id (Fin.snoc (Fin.snoc v x) y) = x from fun x y => by simp [Atom.eval],
    show ∀ x y : M, (Atom.var (Fin.last (n+1)) : Atom M (n+2)).eval id (Fin.snoc (Fin.snoc v x) y) = y from fun x y => by simp [Atom.eval]]

/-- Internal injection gives an internal injection of full powersets, by pure Separation. -/
theorem power_image_exists {a b p q : M} (hp : IsPowerSet E p a) (hq : IsPowerSet E q b)
    (h : InternalInjection E a b) (x : {x // E x p}) :
    ∃ y : {y // E y q}, ∀ z, E z y.val ↔ ∃ u, E u x.val ∧ h.rel u z := by
  have hd : Def E (fun v : Fin 1 → M => ∃ u, E u x.val ∧ h.rel u (v 0)) := by
    apply def_congr (def_ex (def_and (def_mem (.var 1) (.constant x.val))
      (def_rel_apply h.graph (.var 1) (.var 0))))
    intro v
    rfl
  obtain ⟨y,hy⟩ := separate_def K.sep (p := fun z => ∃ u, E u x.val ∧ h.rel u z) hd b
  refine ⟨⟨y,(hq _).2 (fun z hz => ((hy z).1 hz).1)⟩,fun z => ?_⟩
  rw [hy]
  constructor
  · exact And.right
  · rintro ⟨u,hu,hr⟩
    exact ⟨h.right hr,u,hu,hr⟩

noncomputable def power_inj {a b p q : M} (hp : IsPowerSet E p a) (hq : IsPowerSet E q b)
    (h : InternalInjection E a b) : InternalInjection E p q := by
  let f : {x // E x p} → {y // E y q} := fun x => Classical.choose (K.power_image_exists hp hq h x)
  have hf (x : {x // E x p}) : ∀ z, E z (f x).val ↔ ∃ u, E u x.val ∧ h.rel u z := Classical.choose_spec (K.power_image_exists hp hq h x)
  refine ⟨f,?_,?_⟩
  · intro x y hxy
    apply Subtype.ext
    apply K.ext
    intro u
    constructor
    · intro hu
      have hua := (hp _).1 x.property _ hu
      have hmem := (hf x (h.f ⟨u,hua⟩).val).2 ⟨u,hu,hua,rfl⟩
      rw [show f x = f y from hxy] at hmem
      obtain ⟨v,hv,hva,hv'⟩ := (hf y _).1 hmem
      have hh : v = u := congrArg (fun z : {z // E z a} => z.val) (h.injective (Subtype.ext hv'))
      exact hh ▸ hv
    · intro hu
      have hua := (hp _).1 y.property _ hu
      have hmem := (hf y (h.f ⟨u,hua⟩).val).2 ⟨u,hu,hua,rfl⟩
      rw [← hxy] at hmem
      obtain ⟨v,hv,hva,hv'⟩ := (hf x _).1 hmem
      have hh : v = u := congrArg (fun z : {z // E z a} => z.val) (h.injective (Subtype.ext hv'))
      exact hh ▸ hv
  · apply def_congr (def_and (def_mem (.var 0) (.constant p))
      (def_all (def_iff (def_mem (.var 2) (.var 1))
        (def_ex (def_and (def_mem (.var 3) (.var 0)) (def_rel_apply h.graph (.var 3) (.var 2)))))))
    intro v
    change E (v 0) p ∧ (∀ z, E z (v 1) ↔ ∃ u, E u (v 0) ∧ h.rel u z) ↔
      ∃ hx : E (v 0) p, (f ⟨v 0,hx⟩).val = v 1
    constructor
    · rintro ⟨hx,hh⟩
      exact ⟨hx,K.ext _ _ (fun z => (hf _ z).trans (hh z).symm)⟩
    · rintro ⟨hx,hh⟩
      exact ⟨hx,fun z => hh ▸ hf _ z⟩

theorem power_inj_missing {a b p q : M} (hp : IsPowerSet E p a) (hq : IsPowerSet E q b)
    (h : InternalInjection E a b) (y : M) (hy : E y b) (hy' : ∀ u, ¬ h.rel u y) :
    ¬ Function.Surjective (K.power_inj hp hq h).f := by
  intro hs
  have hq' : E (sing K.pair y) q := (hq _).2 (fun z hz => (sing_mem K.pair _ _).1 hz ▸ hy)
  obtain ⟨x,hx⟩ := hs ⟨sing K.pair y,hq'⟩
  have hmem : E y (K.power_inj hp hq h |>.f x).val := by rw [hx]; exact (sing_mem K.pair _ _).2 rfl
  have hf := Classical.choose_spec (K.power_image_exists hp hq h x) y
  change E y (Classical.choose (K.power_image_exists hp hq h x)).val at hmem
  obtain ⟨u,hu,hur⟩ := hf.1 hmem
  exact hy' u hur

/-- Cantor's diagonal rules out even a pure definable injection of the
powerset into its base; no choice or arithmetic is used. -/
theorem cantor_no_inj {a p : M} (hp : IsPowerSet E p a) (h : InternalInjection E p a) : False := by
  have hd : Def E (fun v : Fin 1 → M => ∀ u, h.rel u (v 0) → ¬ E (v 0) u) := by
    apply def_congr (def_all (def_imp (def_rel_apply h.graph (.var 1) (.var 0))
      (def_not (def_mem (.var 0) (.var 1)))))
    intro v
    rfl
  obtain ⟨d,hd'⟩ := separate_def K.sep (p := fun y => ∀ u, h.rel u y → ¬ E y u) hd a
  have hdp : E d p := (hp _).2 (fun y hy => ((hd' y).1 hy).1)
  let y := (h.f ⟨d,hdp⟩).val
  have hy : E y a := (h.f ⟨d,hdp⟩).property
  have hr : h.rel d y := ⟨hdp,rfl⟩
  have hiff : E y d ↔ ¬ E y d := by
    constructor
    · intro hmem
      exact ((hd' _).1 hmem).2 d hr
    · intro hmem
      apply (hd' _).2
      refine ⟨hy,fun u hu => ?_⟩
      obtain ⟨hup,hu'⟩ := hu
      have he : u = d := congrArg (fun z : {z // E z p} => z.val) (h.injective (Subtype.ext hu'))
      exact he.symm ▸ hmem
  tauto

end ZFKit
end Untagged
end StrictHomogeneity

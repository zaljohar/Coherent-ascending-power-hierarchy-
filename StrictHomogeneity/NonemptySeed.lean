import StrictHomogeneity.ExactBoffa

namespace StrictHomogeneity
namespace Untagged
open DefinableMaps
variable {M : Type} {E : M → M → Prop}

def InhabitedSet (E : M → M → Prop) (a : M) : Prop := ∃ x, E x a

def PositivePower (E : M → M → Prop) (b a : M) : Prop :=
  ∀ x, E x b ↔ InhabitedSet E x ∧ ∀ y, E y x → E y a

theorem positivePower_exists [Nonempty M] (hp : HasPowerSets E) (hs : PureSeparation E) :
    ∀ a, ∃ b, PositivePower E b a := by
  intro a
  obtain ⟨c,hc⟩ := hp a
  let φ : Fml M 1 := .ex (.mem (.var 1) (.var 0))
  obtain ⟨b,hb⟩ := CoherentTagged.Hierarchy.paramSeparation hs φ c
  refine ⟨b,fun x => ?_⟩
  rw [hb,hc]
  simp [φ,Fml.eval,Atom.eval,InhabitedSet,and_comm,Fin.snoc]

noncomputable def code (hp : HasPairs E) (zero x : M) := pair hp zero (sing hp x)

theorem code_injective (hp : HasPairs E) {zero : M} (hz : ∀ x, ¬ E x zero) :
    Function.Injective (code hp zero) := by
  intro x y h
  have hm : E (sing hp x) (code hp zero y) := by
    rw [← h]; exact (pair_mem hp _ _ _).2 (Or.inr rfl)
  rcases (pair_mem hp _ _ _).1 hm with h0|hxy
  · exact False.elim (hz x (h0 ▸ (sing_mem hp x x).2 rfl))
  · exact sing_injective hp hxy

theorem code_def (hp : HasPairs E) (he : Extensional E) (zero : M) :
    DefMap E (code hp zero) := by
  apply def_congr (def_ex (def_and (def_pair hp he (.var 0) (.var 0) (.var 2))
    (def_pair hp he (.constant zero) (.var 2) (.var 1))))
  intro v
  change (∃ s, pair hp (v 0) (v 0) = s ∧ pair hp zero s = v 1) ↔ code hp zero (v 0) = v 1
  simp [code,sing]

theorem recoding (hp : HasPairs E) (he : Extensional E) (hr : ParamReplacement E)
    {zero : M} (hz : ∀ x, ¬ E x zero) (a : M) :
    ∃ b, Nonempty (InternalBijection E a b) ∧
      ∀ y, E y b ↔ ∃ x, E x a ∧ code hp zero x = y := by
  obtain ⟨b,hb⟩ := image_exists hr (code_def hp he zero) a
  let f : {x // E x a} → {x // E x b} := fun x =>
    ⟨code hp zero x.val,(hb _).2 ⟨x.val,x.property,rfl⟩⟩
  have hi : Function.Injective f := fun x y h =>
    Subtype.ext (code_injective hp hz (congrArg Subtype.val h))
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx,hxy⟩ := (hb _).1 y.property
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  refine ⟨b,⟨⟨Equiv.ofBijective f ⟨hi,hs⟩,?_⟩⟩,hb⟩
  apply def_congr (def_and (def_mem (.var 0) (.constant a)) (code_def hp he zero))
  intro v
  change E (v 0) a ∧ code hp zero (v 0) = v 1 ↔
    ∃ hx : E (v 0) a, code hp zero (v 0) = v 1
  simp

noncomputable def positiveBijection (he : Extensional E) (hr : ParamReplacement E)
    {f : M → M} (hd : DefMap E f) (hi : Function.Injective f)
    {a b c d : M} (hb : ∀ y, E y b ↔ ∃ x, E x a ∧ f x = y)
    (hc : PositivePower E c a) (hdp : PositivePower E d b) :
    InternalBijection E c d := by
  classical
  let F : M → M := fun x => Classical.choose (image_exists hr hd x)
  have hF (x y : M) : E y (F x) ↔ ∃ z, E z x ∧ f z = y := Classical.choose_spec (image_exists hr hd x) y
  have hFM (x y : M) : E (f y) (F x) ↔ E y x := by simp [hF, hi.eq_iff]
  let g : {x // E x c} → {x // E x d} := fun x => ⟨F x.val, (hdp _).2 ⟨by
      obtain ⟨z,hz⟩ := ((hc _).1 x.property).1
      exact ⟨f z,(hFM _ _).2 hz⟩,by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := (hF _ _).1 hy
      exact (hb _).2 ⟨z,((hc _).1 x.property).2 _ hz,rfl⟩⟩⟩
  have hgi : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    apply he
    intro z
    exact (hFM x.val z).symm.trans
      ((show E (f z) (F x.val) ↔ E (f z) (F y.val) by rw [show F x.val = F y.val from congrArg Subtype.val h]).trans (hFM y.val z))
  have hgs : Function.Surjective g := by
    intro y
    let inv := inverseOnRange f
    obtain ⟨x,hx⟩ := image_exists hr (inverse_def hd hi) y.val
    have hx' : E x c := by
      apply (hc x).2
      refine ⟨?_,?_⟩
      · obtain ⟨w,hw⟩ := ((hdp _).1 y.property).1
        exact ⟨inv w,(hx _).2 ⟨w,hw,rfl⟩⟩
      · intro z hz
        obtain ⟨w,hw,rfl⟩ := (hx _).1 hz
        obtain ⟨u,hu,rfl⟩ := (hb _).1 (((hdp _).1 y.property).2 _ hw)
        rwa [inverse_spec hi]
    refine ⟨⟨x,hx'⟩, Subtype.ext (he _ _ (fun z => ?_))⟩
    change E z (F x) ↔ E z y.val
    constructor
    · intro hz
      obtain ⟨u,hu,rfl⟩ := (hF _ _).1 hz
      obtain ⟨w,hw,hh⟩ := (hx _).1 hu
      obtain ⟨v,hv,rfl⟩ := (hb _).1 (((hdp _).1 y.property).2 _ hw)
      rw [inverse_spec hi] at hh
      simpa [← hh] using hw
    · intro hz
      obtain ⟨u,hu,rfl⟩ := (hb _).1 (((hdp _).1 y.property).2 _ hz)
      exact (hFM _ _).2 ((hx _).2 ⟨f u,hz,inverse_spec hi u⟩)
  let eqv := Equiv.ofBijective g ⟨hgi,hgs⟩
  refine ⟨eqv, ?_⟩
  apply def_congr (def_and (def_mem (.var 0) (.constant c))
    (def_all (def_iff (def_mem (.var 2) (.var 1))
      (def_ex (def_and (def_mem (.var 3) (.var 0))
        (def_rel_apply hd (.var 3) (.var 2)))))))
  intro v
  change E (v 0) c ∧ (∀ z, E z (v 1) ↔ ∃ x, E x (v 0) ∧ f x = z) ↔
    ∃ hx : E (v 0) c, F (v 0) = v 1
  constructor
  · rintro ⟨hx,hh⟩
    exact ⟨hx,he _ _ (fun z => (hF _ _).trans (hh z).symm)⟩
  · rintro ⟨hx,hh⟩
    exact ⟨hx,fun z => hh ▸ hF _ _⟩


end Untagged
end StrictHomogeneity

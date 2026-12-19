import StrictHomogeneity.NonemptyEndpoint

namespace StrictHomogeneity
namespace Untagged
open DefinableMaps
variable {M : Type} {E : M → M → Prop}

/- Pure semantic tools for induction inside arbitrary (also nonstandard) models. -/
theorem separate_def [Nonempty M] (hs : PureSeparation E) {p : M → Prop}
    (hd : Def E (fun v : Fin 1 → M => p (v 0))) (a : M) :
    ∃ b, ∀ x, E x b ↔ E x a ∧ p x := by
  obtain ⟨φ,hφ⟩ := hd
  obtain ⟨b,hb⟩ := CoherentTagged.Hierarchy.paramSeparation hs φ a
  exact ⟨b,fun x => (hb x).trans (and_congr_right fun _ => hφ ![x])⟩

structure ZFKit (E : M → M → Prop) where
  ext : Extensional E
  pair : HasPairs E
  union : CoherentTagged.HasUnions E
  power : HasPowerSets E
  sep : PureSeparation E
  rep : ParamReplacement E
  zero : M
  zero_spec : ∀ x, ¬ E x zero
  foundation : ∀ a, (∃ x, E x a) → ∃ y, E y a ∧ ∀ x, E x y → ¬ E x a
  inf : ∃ a, E zero a ∧ ∀ x, E x a → ∃ y, E y a ∧ CoherentTagged.Successor E x y

theorem kit_of_ZF [Nonempty M] (hZF : ∀ φ ∈ ExactZF.ZF, φ.eval E Empty.elim Fin.elim0) :
    Nonempty (ZFKit E) := by
  have he : Extensional E := by
    simpa [extensionalitySentence,Fml.eval,Atom.eval,Fin.snoc,Extensional] using hZF _ ExactZF.Axiom.ext
  obtain ⟨zero,hz⟩ := (eval_emptySentence E).1 (hZF _ ExactZF.Axiom.empty)
  obtain ⟨a,⟨z,hz',hza⟩,ha⟩ := ExactZF.eval_infinitySentence.1 (hZF _ ExactZF.Axiom.infinity)
  have hzz : z = zero := he _ _ (fun x => iff_of_false (hz' x) (hz x))
  exact ⟨⟨he,(eval_pairingSentence (E := E)).1 (hZF _ ExactZF.Axiom.pair),
    CoherentTagged.eval_unionSentence.1 (hZF _ ExactZF.Axiom.union),
    (eval_powerSetSentence E).1 (hZF _ ExactZF.Axiom.power),
    pureSeparation_of_axioms ExactZF.ZF (fun n φ => ExactZF.Axiom.separation n φ) hZF,
    paramReplacement_of_pure (pureReplacement_of_axioms ExactZF.ZFplus ExactZF.plus_source.2.2.2.2
      (ExactZF.exact_to_plus hZF)),
    zero,hz,(eval_foundationSentence (E := E)).1 (hZF _ ExactZF.Axiom.foundation),
    ⟨a,hzz ▸ hza,ha⟩⟩⟩

namespace ZFKit
variable (K : ZFKit E)

noncomputable def succ (x : M) : M :=
  Classical.choose (CoherentTagged.successors_exist K.pair K.union x)

theorem succ_mem (x y : M) : E y (K.succ x) ↔ E y x ∨ y = x :=
  Classical.choose_spec (CoherentTagged.successors_exist K.pair K.union x) y

include K in
theorem no_self (x : M) : ¬ E x x := by
  intro hx
  obtain ⟨y,hy,h⟩ := K.foundation (sing K.pair x) ⟨x,(sing_mem K.pair x x).2 rfl⟩
  have hxy := (sing_mem K.pair x y).1 hy
  subst y
  exact h x hx ((sing_mem K.pair x x).2 rfl)

theorem succ_injective : Function.Injective K.succ := by
  intro x y h
  have hx : E x (K.succ y) := h ▸ (K.succ_mem x x).2 (Or.inr rfl)
  have hy : E y (K.succ x) := h.symm ▸ (K.succ_mem y y).2 (Or.inr rfl)
  rcases (K.succ_mem y x).1 hx with hx|hxy
  · rcases (K.succ_mem x y).1 hy with hy|hy
    · obtain ⟨z,hz,hz'⟩ := K.foundation (DefinableMaps.pair K.pair x y) ⟨x,(pair_mem K.pair x y x).2 (Or.inl rfl)⟩
      rcases (pair_mem K.pair x y z).1 hz with hzx|hzy
      · subst z; exact False.elim (hz' y hy ((pair_mem K.pair x y y).2 (Or.inr rfl)))
      · subst z; exact False.elim (hz' x hx ((pair_mem K.pair x y x).2 (Or.inl rfl)))
    · exact hy.symm
  · exact hxy

theorem succ_ne_zero (x : M) : K.succ x ≠ K.zero := by
  intro h
  exact K.zero_spec x (h ▸ (K.succ_mem x x).2 (Or.inr rfl))

theorem def_succ {n} (a b : Atom M n) :
    Def E (fun v => K.succ (a.eval id v) = b.eval id v) := by
  apply def_congr (def_all (def_iff
    (def_mem (.var (Fin.last n)) (b.rename Fin.castSucc))
    (def_or (def_mem (.var (Fin.last n)) (a.rename Fin.castSucc))
      (def_eq (.var (Fin.last n)) (a.rename Fin.castSucc)))))
  intro v
  have hv (x : M) : Fin.snoc v x ∘ Fin.castSucc = v := by funext i; simp
  simp only [Atom.eval_rename,hv,show ∀ x : M, (Atom.var (Fin.last n) : Atom M (n+1)).eval id (Fin.snoc v x) = x from fun x => by simp [Atom.eval]]
  exact ⟨fun h => K.ext _ _ (fun x => (K.succ_mem _ _).trans (h x).symm),
    fun h x => h ▸ K.succ_mem _ _⟩

def Inductive (a : M) : Prop := E K.zero a ∧ ∀ x, E x a → E (K.succ x) a

theorem def_inductive {n} (a : Atom M n) : Def E (fun v => K.Inductive (a.eval id v)) := by
  apply def_congr (def_and (def_mem (.constant K.zero) a)
    (def_all (def_imp (def_mem (.var (Fin.last n)) (a.rename Fin.castSucc))
      (def_ex (def_and (K.def_succ (.var (Fin.last n).castSucc) (.var (Fin.last (n+1))))
        (def_mem (.var (Fin.last (n+1))) ((a.rename Fin.castSucc).rename Fin.castSucc)))))))
  intro v
  have hv (x : M) : Fin.snoc v x ∘ Fin.castSucc = v := by funext i; simp
  simp only [Inductive, Atom.eval_rename,← Function.comp_assoc,hv]
  simp only [show ∀ x : M, (Atom.var (Fin.last n) : Atom M (n+1)).eval id (Fin.snoc v x) = x from fun x => by simp [Atom.eval],
    show ∀ x y : M, (Atom.var (Fin.last n).castSucc : Atom M (n+2)).eval id (Fin.snoc (Fin.snoc v x) y) = x from fun x y => by simp [Atom.eval],
    show ∀ x y : M, (Atom.var (Fin.last (n+1)) : Atom M (n+2)).eval id (Fin.snoc (Fin.snoc v x) y) = y from fun x y => by simp [Atom.eval]]
  simp [Atom.eval]

theorem omega_exists [Nonempty M] :
    ∃ w, ∀ x, E x w ↔ ∀ a, K.Inductive a → E x a := by
  obtain ⟨a,ha,h⟩ := K.inf
  have ha' : K.Inductive a := by
    refine ⟨ha,fun x hx => ?_⟩
    obtain ⟨y,hy,hy'⟩ := h x hx
    have he : K.succ x = y := K.ext _ _ (fun z => (K.succ_mem _ _).trans (hy' z).symm)
    exact he.symm ▸ hy
  have hd : Def E (fun v : Fin 1 → M => ∀ a, K.Inductive a → E (v 0) a) := by
    apply def_congr (def_all (def_imp (K.def_inductive (.var 1))
      (def_mem (.var 0) (.var 1))))
    intro v
    simp [Atom.eval,Fin.snoc]
  obtain ⟨w,hw⟩ := separate_def K.sep (p := fun x => ∀ a, K.Inductive a → E x a) hd a
  exact ⟨w,fun x => (hw x).trans ⟨fun h => h.2,fun h => ⟨h a ha',h⟩⟩⟩

structure NatDomain where
  w : M
  spec : ∀ x, E x w ↔ ∀ a, K.Inductive a → E x a

noncomputable def natDomain [Nonempty M] : NatDomain K :=
  ⟨Classical.choose K.omega_exists,Classical.choose_spec K.omega_exists⟩

namespace NatDomain
variable {K} (N : NatDomain K)

theorem zero_mem : E K.zero N.w := (N.spec _).2 (fun a ha => ha.1)

theorem succ_closed {x : M} (hx : E x N.w) : E (K.succ x) N.w :=
  (N.spec _).2 (fun a ha => ha.2 _ ((N.spec _).1 hx a ha))

theorem induction [Nonempty M] {p : M → Prop} (hd : Def E (fun v : Fin 1 → M => p (v 0)))
    (h0 : p K.zero) (hs : ∀ x, E x N.w → p x → p (K.succ x)) :
    ∀ x, E x N.w → p x := by
  obtain ⟨a,ha⟩ := separate_def K.sep hd N.w
  have hi : K.Inductive a := ⟨(ha _).2 ⟨N.zero_mem,h0⟩,fun x hx =>
    (ha _).2 ⟨N.succ_closed ((ha _).1 hx).1,hs x ((ha _).1 hx).1 ((ha _).1 hx).2⟩⟩
  exact fun x hx => ((ha x).1 ((N.spec x).1 hx a hi)).2

theorem cases_nat [Nonempty M] {x : M} (hx : E x N.w) :
    x = K.zero ∨ ∃ y, E y N.w ∧ x = K.succ y := by
  apply N.induction (p := fun x => x = K.zero ∨ ∃ y, E y N.w ∧ x = K.succ y) _ (Or.inl rfl)
    (fun x hx _ => Or.inr ⟨x,hx,rfl⟩) x hx
  apply def_congr (def_or (def_eq (.var 0) (.constant K.zero))
    (def_ex (def_and (def_mem (.var 1) (.constant N.w)) (K.def_succ (.var 1) (.var 0)))))
  intro v
  simp [Atom.eval,Fin.snoc,eq_comm]

theorem members_nat [Nonempty M] {x : M} (hx : E x N.w) : ∀ y, E y x → E y N.w := by
  apply N.induction (p := fun x => ∀ y, E y x → E y N.w) _ (fun y h => False.elim (K.zero_spec y h))
    _ x hx
  · apply def_congr (def_all (def_imp (def_mem (.var 1) (.var 0)) (def_mem (.var 1) (.constant N.w))))
    intro v
    simp [Atom.eval,Fin.snoc]
  · intro x hx ih y hy
    rcases (K.succ_mem _ _).1 hy with h|rfl
    · exact ih _ h
    · exact hx

theorem transitive_nat [Nonempty M] {x : M} (hx : E x N.w) : ∀ y z, E y x → E z y → E z x := by
  apply N.induction (p := fun x => ∀ y z, E y x → E z y → E z x) _
    (fun y z h _ => False.elim (K.zero_spec y h)) _ x hx
  · apply def_congr (def_all (def_all (def_imp (def_mem (.var 1) (.var 0))
      (def_imp (def_mem (.var 2) (.var 1)) (def_mem (.var 2) (.var 0))))))
    intro v
    simp [Atom.eval,Fin.snoc]
  · intro x hx ih y z hy hz
    apply (K.succ_mem _ _).2
    left
    rcases (K.succ_mem _ _).1 hy with h|rfl
    · exact ih _ _ h hz
    · exact hz

end NatDomain
end ZFKit
end Untagged
end StrictHomogeneity

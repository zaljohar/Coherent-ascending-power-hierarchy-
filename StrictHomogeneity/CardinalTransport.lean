import StrictHomogeneity.Recoding

namespace StrictHomogeneity
namespace DefinableMaps

variable {M : Type} {E : M → M → Prop}

/-- Automorphisms preserve all pure formulas with transported parameters. -/
theorem eval_auto (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    {n : ℕ} (φ : Fml M n) (v : Fin n → M) :
    φ.eval E j (j ∘ v) ↔ φ.eval E id v := by
  have ha {k : ℕ} (a : Atom M k) (w : Fin k → M) : a.eval j (j ∘ w) = j (a.eval id w) := by cases a <;> rfl
  induction φ with
  | bot => rfl
  | equal a b => simp [Fml.eval, ha]
  | mem a b => simp [Fml.eval, ha,hj]
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ v) (ihψ v)
  | all φ ih =>
    simp only [Fml.eval]
    constructor
    · intro h x
      have hv : Fin.snoc (j ∘ v) (j x) = j ∘ Fin.snoc v x := by
        funext i; refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [Function.comp_def]
      exact (ih (Fin.snoc v x)).1 (hv ▸ h (j x))
    · intro h x
      obtain ⟨y,rfl⟩ := j.surjective x
      have hv : Fin.snoc (j ∘ v) (j y) = j ∘ Fin.snoc v y := by
        funext i; refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [Function.comp_def]
      exact hv.symm ▸ (ih (Fin.snoc v y)).2 (h y)

theorem def_auto (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    {n : ℕ} {P : (Fin n → M) → Prop} (hP : Def E P) :
    Def E (fun v => P (j.symm ∘ v)) := by
  obtain ⟨φ,hφ⟩ := hP
  refine ⟨φ.mapConsts j, fun v => ?_⟩
  rw [Fml.eval_mapConsts]
  have hv : j ∘ (j.symm ∘ v) = v := by funext i; simp [Function.comp_def]
  simpa only [hv, Function.id_comp] using (eval_auto j hj φ (j.symm ∘ v)).trans (hφ _)

def autoElements (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y) (a : M) :
    {x // E x a} ≃ {x // E x (j a)} where
  toFun x := ⟨j x.val, (hj _ _).2 x.property⟩
  invFun x := ⟨j.symm x.val, (hj _ _).1 (by simpa using x.property)⟩
  left_inv x := Subtype.ext (j.symm_apply_apply _)
  right_inv x := Subtype.ext (j.apply_symm_apply _)

noncomputable def InternalBijection.auto {a b : M} (h : InternalBijection E a b)
    (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y) :
    InternalBijection E (j a) (j b) where
  equiv := (autoElements j hj a).symm.trans (h.equiv.trans (autoElements j hj b))
  graph := by
    apply def_congr (def_auto j hj h.graph)
    intro v
    change h.rel (j.symm (v 0)) (j.symm (v 1)) ↔
      ∃ hx : E (v 0) (j a),
        j (h.equiv ⟨j.symm (v 0), (hj _ _).1 (by simpa using hx)⟩).val = v 1
    constructor
    · rintro ⟨hx,hh⟩
      have hx' : E (v 0) (j a) := by simpa using (hj _ _).2 hx
      exact ⟨hx', (j.apply_eq_iff_eq_symm_apply).2 hh⟩
    · rintro ⟨hx,hh⟩
      refine ⟨(hj _ _).1 (by simpa using hx), ?_⟩
      exact (j.apply_eq_iff_eq_symm_apply).1 hh

/-- A definable injection yields a definable inverse on its range, extended
by identity elsewhere. The extension is used only for Replacement. -/
noncomputable def inverseOnRange (f : M → M) : M → M := by
  classical
  exact fun y => if h : ∃ x, f x = y then Classical.choose h else y

theorem inverse_spec {f : M → M} (hi : Function.Injective f) (x : M) :
    inverseOnRange f (f x) = x := by
  classical
  unfold inverseOnRange
  rw [dif_pos ⟨x,rfl⟩]
  exact hi (Classical.choose_spec (show ∃ z, f z = f x from ⟨x,rfl⟩))

theorem inverse_def {f : M → M} (hd : DefMap E f) (hi : Function.Injective f) :
    DefMap E (inverseOnRange f) := by
  apply def_congr (def_or (def_rel_apply hd (.var 1) (.var 0))
    (def_and (def_not (def_ex (def_rel_apply hd (.var 2) (.var 0))))
      (def_eq (.var 0) (.var 1))))
  intro v
  change (f (v 1) = v 0 ∨ (¬ ∃ x, f x = v 0) ∧ v 0 = v 1) ↔
    inverseOnRange f (v 0) = v 1
  classical
  by_cases h : ∃ x, f x = v 0
  · obtain ⟨x,hx⟩ := h
    have h' : ∃ y, f y = v 0 := ⟨x,hx⟩
    rw [← hx, inverse_spec hi]
    simp [hi.eq_iff, eq_comm]
  · have hh : f (v 1) ≠ v 0 := fun hh => h ⟨_,hh⟩
    simp [inverseOnRange, h, hh]

/-- Image map for a definable injection, applied to all internal subsets
of its domain set. -/
noncomputable def powerBijection (he : Extensional E) (hr : ParamReplacement E)
    {f : M → M} (hd : DefMap E f) (hi : Function.Injective f)
    {a b c d : M} (hb : ∀ y, E y b ↔ ∃ x, E x a ∧ f x = y)
    (hc : IsPowerSet E c a) (hdp : IsPowerSet E d b) :
    InternalBijection E c d := by
  classical
  let F : M → M := fun x => Classical.choose (image_exists hr hd x)
  have hF (x y : M) : E y (F x) ↔ ∃ z, E z x ∧ f z = y := Classical.choose_spec (image_exists hr hd x) y
  have hFM (x y : M) : E (f y) (F x) ↔ E y x := by simp [hF, hi.eq_iff]
  let g : {x // E x c} → {x // E x d} := fun x => ⟨F x.val, (hdp _).2 (by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := (hF _ _).1 hy
      exact (hb _).2 ⟨z,(hc _).1 x.property _ hz,rfl⟩)⟩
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
      intro z hz
      obtain ⟨w,hw,rfl⟩ := (hx _).1 hz
      obtain ⟨u,hu,rfl⟩ := (hb _).1 ((hdp _).1 y.property _ hw)
      rwa [inverse_spec hi]
    refine ⟨⟨x,hx'⟩, Subtype.ext (he _ _ (fun z => ?_))⟩
    change E z (F x) ↔ E z y.val
    constructor
    · intro hz
      obtain ⟨u,hu,rfl⟩ := (hF _ _).1 hz
      obtain ⟨w,hw,hh⟩ := (hx _).1 hu
      obtain ⟨v,hv,rfl⟩ := (hb _).1 ((hdp _).1 y.property _ hw)
      rw [inverse_spec hi] at hh
      simpa [← hh] using hw
    · intro hz
      obtain ⟨u,hu,rfl⟩ := (hb _).1 ((hdp _).1 y.property _ hz)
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

theorem recoded_disjoint (hp : HasPairs E) (hn : ∀ x, ¬ E x x)
    {a b d : M} (hb : ∀ y, E y b ↔ ∃ x, E x a ∧ recode hp x = y)
    (hd : IsPowerSet E d b)
    (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y) :
    ∀ x, E x (j b) → ¬ E x d := by
  intro x hx hxd
  obtain ⟨y,rfl⟩ := j.surjective x
  obtain ⟨u,hu,rfl⟩ := (hb _).1 ((hj _ _).1 hx)
  obtain ⟨z,hz,s,t,hst,hs,ht⟩ := recode_shape hp hn u
  have hjz : E (j z) (j (recode hp u)) := (hj _ _).2 ((hz _).2 rfl)
  obtain ⟨v,hv,hvv⟩ := (hb _).1 ((hd _).1 hxd _ hjz)
  obtain ⟨w,hw,_⟩ := recode_shape hp hn v
  have hs' : j s = w := (hw _).1 (hvv.symm ▸ (hj _ _).2 hs)
  have ht' : j t = w := (hw _).1 (hvv.symm ▸ (hj _ _).2 ht)
  exact hst (j.injective (hs'.trans ht'.symm))

/-- Source bridge with the only Scott-cardinal consequence exposed:
an internally definable bijection j(a) → P(a). No disjointness,
recoding, exchange or lifting assumption is present. -/
theorem cardinal_shift_to_data
    (hp : HasPowerSets E) (he : Extensional E) (hpair : HasPairs E)
    (hr : ParamReplacement E) (hn : ∀ x, ¬ E x x)
    (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (a c : M) (hc : IsPowerSet E c a) (h : InternalBijection E (j a) c) :
    Nonempty (BoffaPermutationData E) := by
  obtain ⟨b,⟨r⟩,hb⟩ := recodedBijection hpair he hr a
  obtain ⟨d,hd⟩ := hp b
  let g := powerBijection he hr (recode_definable hpair he) (recode_injective hpair) hb hc hd
  let h' := (r.auto j hj).symm.trans (h.trans g)
  let disj := recoded_disjoint hpair hn hb hd j hj
  exact ⟨data_from_seed j hj hp he b d hd h'.equiv disj
    (liftSystem he hr) (exchange_definable h' disj)⟩

theorem cardinal_shift_to_full (S : Set (Fml Empty 0))
    [Nonempty M] (hS : ∀ φ ∈ S, φ.eval E Empty.elim Fin.elim0)
    (hp : HasPowerSets E) (he : Extensional E) (hpair : HasPairs E)
    (hr : ParamReplacement E) (hn : ∀ x, ¬ E x x)
    (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (a c : M) (hc : IsPowerSet E c a) (h : InternalBijection E (j a) c) :
    Satisfiable (FullTheory S) := by
  obtain ⟨D⟩ := cardinal_shift_to_data hp he hpair hr hn j hj a c hc h
  exact permutationData_satisfiable_full S hS he
    (fun a => ⟨sing hpair a,sing_mem hpair a⟩) D

end DefinableMaps
end StrictHomogeneity

#print axioms StrictHomogeneity.DefinableMaps.cardinal_shift_to_full

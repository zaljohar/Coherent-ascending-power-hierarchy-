import StrictHomogeneity.ExactBoffa

namespace StrictHomogeneity.WeakBoffa
open DefinableMaps CoherentTagged
variable {M : Type} {E : M → M → Prop}

-- All subset images here are taken inside an existing codomain.
theorem image_exists [Nonempty M] (sep : PureSeparation E)
    {a b p q : M} (_hp : IsPowerSet E p a) (hq : IsPowerSet E q b)
    (h : InternalBijection E a b) (x : {x // E x p}) :
    ∃ y : {y // E y q}, ∀ z, E z y.val ↔ ∃ u, E u x.val ∧ h.rel u z := by
  have hd : Def E (fun v : Fin 1 → M => ∃ u, E u x.val ∧ h.rel u (v 0)) := by
    apply def_congr (def_ex (def_and (def_mem (.var 1) (.constant x.val))
      (def_rel_apply h.graph (.var 1) (.var 0))))
    intro v; rfl
  obtain ⟨φ,hφ⟩ := hd
  obtain ⟨y,hy0⟩ := CoherentTagged.Hierarchy.paramSeparation sep φ b
  have hy (z : M) : E z y ↔ E z b ∧ ∃ u, E u x.val ∧ h.rel u z :=
    (hy0 z).trans (and_congr_right fun _ => hφ ![z])
  refine ⟨⟨y,(hq _).2 (fun z hz => ((hy z).1 hz).1)⟩,fun z => ?_⟩
  rw [hy]
  exact ⟨And.right,fun ⟨u,hu,hr⟩ => ⟨h.rel_right hr,u,hu,hr⟩⟩

noncomputable def powerMap [Nonempty M] (sep : PureSeparation E)
    {a b p q : M} (hp : IsPowerSet E p a) (hq : IsPowerSet E q b)
    (h : InternalBijection E a b) (x : {x // E x p}) : {y // E y q} :=
  Classical.choose (image_exists sep hp hq h x)

theorem powerMap_mem [Nonempty M] (sep : PureSeparation E)
    {a b p q : M} (hp : IsPowerSet E p a) (hq : IsPowerSet E q b)
    (h : InternalBijection E a b) (x : {x // E x p}) (u : {u // E u a}) :
    E (h.equiv u).val (powerMap sep hp hq h x).val ↔ E u.val x.val := by
  rw [show ∀ z, E z (powerMap sep hp hq h x).val ↔ ∃ v, E v x.val ∧ h.rel v z from
    Classical.choose_spec (image_exists sep hp hq h x)]
  constructor
  · rintro ⟨v,hv,hva,he⟩
    have hh := congrArg Subtype.val (h.equiv.injective (Subtype.ext he))
    exact hh ▸ hv
  · intro hu; exact ⟨u.val,hu,u.property,rfl⟩

noncomputable def powerLift [Nonempty M] (he : Extensional E) (sep : PureSeparation E)
    {a b p q : M} (hp : IsPowerSet E p a) (hq : IsPowerSet E q b)
    (h : InternalBijection E a b) : InternalBijection E p q := by
  let f := powerMap sep hp hq h
  have hf (x : {x // E x p}) (u : {u // E u a}) :
      E (h.equiv u).val (f x).val ↔ E u.val x.val := powerMap_mem sep hp hq h x u
  let g := powerMap sep hq hp h.symm
  have hg (y : {y // E y q}) (u : {u // E u b}) :
      E (h.equiv.symm u).val (g y).val ↔ E u.val y.val :=
    powerMap_mem sep hq hp h.symm y u
  have hfg (y : {y // E y q}) : f (g y) = y := by
    apply Subtype.ext
    apply he
    intro z
    by_cases hz : E z b
    · let u := h.equiv.symm ⟨z,hz⟩
      have hu : (h.equiv u).val = z := congrArg Subtype.val (h.equiv.apply_symm_apply ⟨z,hz⟩)
      simpa only [hu] using (hf (g y) u).trans (hg y ⟨z,hz⟩)
    · exact iff_of_false (fun hh => hz ((hq _).1 (f (g y)).property _ hh))
        (fun hh => hz ((hq _).1 y.property _ hh))
  have hgf (x : {x // E x p}) : g (f x) = x := by
    apply Subtype.ext
    apply he
    intro z
    by_cases hz : E z a
    · let u := h.equiv ⟨z,hz⟩
      have hu : (h.equiv.symm u).val = z := congrArg Subtype.val (h.equiv.symm_apply_apply ⟨z,hz⟩)
      simpa only [hu] using (hg (f x) u).trans (hf x ⟨z,hz⟩)
    · exact iff_of_false (fun hh => hz ((hp _).1 (g (f x)).property _ hh))
        (fun hh => hz ((hp _).1 x.property _ hh))
  refine ⟨⟨f,g,hgf,hfg⟩,?_⟩
  apply def_congr (def_and (def_mem (.var 0) (.constant p))
    (def_all (def_iff (def_mem (.var 2) (.var 1))
      (def_ex (def_and (def_mem (.var 3) (.var 0)) (def_rel_apply h.graph (.var 3) (.var 2)))))))
  intro v
  change E (v 0) p ∧ (∀ z, E z (v 1) ↔ ∃ u, E u (v 0) ∧ h.rel u z) ↔
    ∃ hx : E (v 0) p, (f ⟨v 0,hx⟩).val = v 1
  constructor
  · rintro ⟨hx,hh⟩
    exact ⟨hx,he _ _ (fun z => (Classical.choose_spec (image_exists sep hp hq h ⟨v 0,hx⟩) z).trans (hh z).symm)⟩
  · rintro ⟨hx,hh⟩
    exact ⟨hx,fun z => hh ▸ Classical.choose_spec (image_exists sep hp hq h ⟨v 0,hx⟩) z⟩

theorem powerLift_mem [Nonempty M] (he : Extensional E) (sep : PureSeparation E)
    {a b p q : M} (hp : IsPowerSet E p a) (hq : IsPowerSet E q b)
    (h : InternalBijection E a b) (x : {x // E x p}) (u : {u // E u a}) :
    E (h.equiv u).val ((powerLift he sep hp hq h).equiv x).val ↔ E u.val x.val :=
  powerMap_mem sep hp hq h x u

theorem auto_power (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    {a p : M} (hp : IsPowerSet E p a) : IsPowerSet E (j p) (j a) := by
  intro z
  obtain ⟨w,rfl⟩ := j.surjective z
  rw [hj,hp]
  constructor
  · intro h x hx
    obtain ⟨y,rfl⟩ := j.surjective x
    exact (hj _ _).2 (h y ((hj _ _).1 hx))
  · intro h x hx
    exact (hj _ _).1 (h (j x) ((hj _ _).2 hx))

noncomputable def tower (hp : HasPowerSets E) (a : M) : ℕ → M
  | 0 => a
  | n+1 => Classical.choose (hp (tower hp a n))

theorem tower_power (hp : HasPowerSets E) (a : M) (n : ℕ) :
    IsPowerSet E (tower hp a (n+1)) (tower hp a n) := Classical.choose_spec (hp _)

structure Ascending (E : M → M → Prop) where
  B : ℕ → M
  power : ∀ n, IsPowerSet E (B (n+1)) (B n)
  step : (n : ℕ) → {x // E x (B n)} ≃ {x // E x (B (n+1))}
  coherent : ∀ n (x : {x // E x (B n)}) (y : {y // E y (B (n+1))}),
    E (step n x).val (step (n+1) y).val ↔ E x.val y.val

noncomputable def lifts [Nonempty M] (he : Extensional E) (sep : PureSeparation E)
    (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (B : ℕ → M) (hp : ∀ n, IsPowerSet E (B (n+1)) (B n))
    (seed : InternalBijection E (j (B 0)) (B 1)) :
    (n : ℕ) → InternalBijection E (j (B n)) (B (n+1))
  | 0 => seed
  | n+1 => powerLift he sep (auto_power j hj (hp n)) (hp (n+1)) (lifts he sep j hj B hp seed n)

noncomputable def ascending [Nonempty M] (he : Extensional E) (sep : PureSeparation E)
    (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (B : ℕ → M) (hp : ∀ n, IsPowerSet E (B (n+1)) (B n))
    (seed : InternalBijection E (j (B 0)) (B 1)) : Ascending E := by
  let L := lifts he sep j hj B hp seed
  refine ⟨B,hp,fun n => (autoElements j hj (B n)).trans (L n).equiv,?_⟩
  intro n x y
  change E ((L n).equiv (autoElements j hj (B n) x)).val
      ((L (n+1)).equiv (autoElements j hj (B (n+1)) y)).val ↔ E x.val y.val
  exact (powerLift_mem he sep (auto_power j hj (hp n)) (hp (n+1)) (L n)
    (autoElements j hj (B (n+1)) y) (autoElements j hj (B n) x)).trans (hj _ _)

namespace Ascending
variable (H : Ascending E)
def Carrier (n : ℕ) := {x // E x (H.B n)}
noncomputable def walk : (n : ℕ) → H.Carrier 0 ≃ H.Carrier n
  | 0 => Equiv.refl _
  | n+1 => (walk n).trans (H.step n)

def collapsed (x y : H.Carrier 0) : Prop := E x.val (H.step 0 y).val

theorem walk_mem (n : ℕ) (x y : H.Carrier 0) :
    E (H.walk n x).val (H.walk (n+1) y).val ↔ H.collapsed x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (H.coherent n (H.walk n x) (H.walk (n+1) y)).trans ih

theorem extensionality (he : Extensional E) : Extensional H.collapsed := by
  intro a b hab
  apply (H.step 0).injective
  apply Subtype.ext
  apply he
  intro z
  by_cases hz : E z (H.B 0)
  · exact hab ⟨z,hz⟩
  · exact iff_of_false (fun h => hz ((H.power 0 _).1 (H.step 0 a).property _ h))
      (fun h => hz ((H.power 0 _).1 (H.step 0 b).property _ h))

-- Nonnegative typed predication: a single lower bound for all binders can
-- be taken by syntactic induction. Only pure membership is used.
theorem predication {n : ℕ} {φ : Fml Empty n} {ρ : Fin n → ℤ}
    (h : Typed none φ ρ) :
    ∃ lower : ℤ, ∀ b : ℤ, lower ≤ b → (∀ i, 0 ≤ ρ i + b) →
      ∃ ψ : Fml M n, ∀ w : Fin n → H.Carrier 0,
        ψ.eval E id (fun i => (H.walk (ρ i+b).toNat (w i)).val) ↔
          φ.eval H.collapsed Empty.elim w := by
  induction φ with
  | bot => exact ⟨0,fun _ _ _ => ⟨.bot,fun _ => Iff.rfl⟩⟩
  | equal a c =>
    cases a with
    | constant c => exact c.elim
    | var i =>
      cases c with
      | constant c => exact c.elim
      | var j =>
        have ht : ρ i = ρ j := h
        refine ⟨0,fun b _ _ => ⟨.equal (.var i) (.var j),fun w => ?_⟩⟩
        simp only [Fml.eval,Atom.eval]
        rw [ht]
        exact ⟨fun h => (H.walk _).injective (Subtype.ext h),fun h => congrArg (fun x => (H.walk (ρ j+b).toNat x).val) h⟩
  | mem a c =>
    cases a with
    | constant c => exact c.elim
    | var i =>
      cases c with
      | constant c => exact c.elim
      | var j =>
        have ht : ρ j = ρ i + 1 := h
        refine ⟨0,fun b _ hb => ⟨.mem (.var i) (.var j),fun w => ?_⟩⟩
        have ht' : (ρ j+b).toNat = (ρ i+b).toNat+1 := by have := hb i; omega
        simp only [Fml.eval,Atom.eval]
        rw [ht']
        exact H.walk_mem _ _ _
  | imp a c iha ihc =>
    obtain ⟨l,hl⟩ := iha h.1
    obtain ⟨m,hm⟩ := ihc h.2
    refine ⟨max l m,fun b hb hn => ?_⟩
    obtain ⟨p,hp⟩ := hl b (le_trans (le_max_left _ _) hb) hn
    obtain ⟨q,hq⟩ := hm b (le_trans (le_max_right _ _) hb) hn
    exact ⟨.imp p q,fun w => imp_congr (hp w) (hq w)⟩
  | @all n φ ih =>
    obtain ⟨t,_,hφ⟩ := h
    obtain ⟨l,hl⟩ := ih hφ
    refine ⟨max l (-t),fun b hb hn => ?_⟩
    have ht : 0 ≤ t+b := by have := le_trans (le_max_right l (-t)) hb; omega
    have hbb : ∀ i, 0 ≤ Fin.snoc (α := fun _ => ℤ) ρ t i + b := by
      intro i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hn,ht]
    obtain ⟨ψ,hψ⟩ := hl b (le_trans (le_max_left _ _) hb) hbb
    let k := (t+b).toNat
    refine ⟨.all (.imp (.mem (.var (Fin.last n)) (.constant (H.B k))) ψ),fun w => ?_⟩
    have hw (a : H.Carrier 0) :
        (fun i => (H.walk (Fin.snoc (α := fun _ => ℤ) ρ t i+b).toNat (Fin.snoc (α := fun _ => H.Carrier 0) w a i)).val) =
        Fin.snoc (fun i => (H.walk (ρ i+b).toNat (w i)).val) (H.walk k a).val := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]
        exact congrArg (fun t : ℤ => (H.walk (t+b).toNat a).val) (Fin.snoc_last (α := fun _ => ℤ) t ρ)
      · simp only [Fin.snoc_castSucc]
        exact congrArg (fun t : ℤ => (H.walk (t+b).toNat (w j)).val) (Fin.snoc_castSucc (α := fun _ => ℤ) t ρ j)
    simp only [Fml.eval,Atom.eval,Fin.snoc_last,id_eq]
    constructor
    · intro hh a
      apply (hψ (Fin.snoc w a)).1
      rw [hw]
      exact hh _ (H.walk k a).property
    · intro hh x hx
      obtain ⟨a,ha⟩ := (H.walk k).surjective ⟨x,hx⟩
      have hh' := (hψ (Fin.snoc w a)).2 (hh a)
      rw [hw,ha] at hh'
      exact hh'

theorem comprehension [Nonempty M] (sep : PureSeparation E)
    (n : ℕ) (φ : Fml Empty (n+1)) (h : ∃ ρ, Typed none φ ρ)
    (w : Fin n → H.Carrier 0) :
    ∃ a : H.Carrier 0, ∀ x, H.collapsed x a ↔ φ.eval H.collapsed Empty.elim (Fin.snoc w x) := by
  obtain ⟨ρ,hρ⟩ := h
  obtain ⟨c,hc⟩ := H.predication hρ
  let b := max c (∑ i : Fin (n+1), |ρ i|)
  have hb (i : Fin (n+1)) : 0 ≤ ρ i+b := by
    have hsum : |ρ i| ≤ ∑ j : Fin (n+1), |ρ j| :=
      Finset.single_le_sum (f := fun j : Fin (n+1) => |ρ j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have hab := neg_le_abs (ρ i)
    have hh : (∑ i : Fin (n+1), |ρ i|) ≤ b := le_max_right _ _
    omega
  obtain ⟨ψ,hψ⟩ := hc b (le_max_left _ _) hb
  let k := (ρ (Fin.last n)+b).toNat
  let s : Fin (n+1) → Atom M 1 := Fin.lastCases (.var 0)
    (fun i => .constant (H.walk (ρ i.castSucc+b).toNat (w i)).val)
  obtain ⟨a,ha⟩ := CoherentTagged.Hierarchy.paramSeparation sep (substFml ψ s) (H.B k)
  have hka : E a (H.B (k+1)) := (H.power k a).2 (fun x hx => (ha x).1 hx |>.1)
  let u := (H.walk (k+1)).symm ⟨a,hka⟩
  have hu : (H.walk (k+1) u).val = a := congrArg Subtype.val ((H.walk (k+1)).apply_symm_apply ⟨a,hka⟩)
  refine ⟨u,fun x => ?_⟩
  have hmem := H.walk_mem k x u
  rw [hu,ha] at hmem
  have heval := eval_substFml (E := E) ψ s ![(H.walk k x).val]
  have hvals : (fun i => (s i).eval id ![(H.walk k x).val]) =
      (fun i => (H.walk (ρ i+b).toNat (Fin.snoc (α := fun _ => H.Carrier 0) w x i)).val) := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [s,Atom.eval,k]
  rw [hvals] at heval
  exact hmem.symm.trans (⟨fun h => (heval.trans (hψ _)).1 h.2,
    fun h => ⟨(H.walk k x).property,(heval.trans (hψ _)).2 h⟩⟩)

end Ascending

/-- Scott shift suffices, without rank existence or either replacement schema.
The rank comparison is the one in the assumed shift, not a new axiom. -/
theorem NF_from_shift [Nonempty M] (he : Extensional E) (hp : HasPowerSets E)
    (hpair : HasPairs E) (sep : PureSeparation E)
    (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (lowerRank : M → M → Prop) (shift : ScottShift hpair lowerRank j) :
    ∃ H : Ascending E, NFModel H.collapsed := by
  obtain ⟨κ,a,p,ha,hκ,hp',hjκ⟩ := shift
  obtain ⟨g,hg⟩ := ((hjκ.2 (j a)).1 ((hj _ _).2 ha)).1
  let B : ℕ → M := fun n => match n with
    | 0 => a
    | n+1 => tower hp p n
  have hB (n : ℕ) : IsPowerSet E (B (n+1)) (B n) := by
    cases n with
    | zero => exact hp'
    | succ n => exact tower_power hp p n
  let seed : InternalBijection E (j (B 0)) (B 1) := codedToInternal hpair he hg
  let H := ascending he sep j hj B hB seed
  have hn : Nonempty (H.Carrier 0) := by
    have ht : E (H.B 0) (H.B 1) := (H.power 0 _).2 (fun x hx => hx)
    exact ⟨(H.step 0).symm ⟨H.B 0,ht⟩⟩
  exact ⟨H,⟨hn,H.extensionality he,H.comprehension sep⟩⟩

end StrictHomogeneity.WeakBoffa
#print axioms StrictHomogeneity.WeakBoffa.NF_from_shift

namespace StrictHomogeneity.WeakBoffa
open FirstOrder Language DefinableMaps CoherentTagged ExactFO
open ExactFO.Source

/-- Exact pure axioms used by the construction (no Separation with j). -/
def Core (S : Set (Fml Empty 0)) : Prop :=
  extensionalitySentence ∈ S ∧ pairingSentence ∈ S ∧ powerSetSentence ∈ S ∧
  ∀ n (φ : Fml Empty (n+1)), separationSentence φ ∈ S

/-- No change to the three fixed Boffa j axioms; only vary the pure base. -/
def BoffaOver (S : Set (Fml Empty 0)) (cmp : Fml Empty 2) : (lang Empty).Theory :=
  (pure '' S) ∪ {bijectiveAx, automorphismAx, cardinalAx cmp}

/-- This applies to any additional pure rank, Foundation, Infinity, or
restricted Replacement axioms the user includes in S. -/
theorem from_boffa_over (S : Set (Fml Empty 0)) (cmp : Fml Empty 2)
    (hcore : Core S) (h : (BoffaOver S cmp).IsSatisfiable) :
    ∃ (M : Type) (_ : Nonempty M) (E : M → M → Prop),
      (∀ φ ∈ S, φ.eval E Empty.elim Fin.elim0) ∧
      ∃ H : Ascending E, NFModel H.collapsed := by
  obtain ⟨M⟩ := h
  let E := rel (C := Empty) M
  have hr {φ : (lang Empty).Sentence} (ha : φ ∈ BoffaOver S cmp) : M ⊨ φ :=
    Theory.realize_sentence_of_mem (BoffaOver S cmp) ha
  have hS : ∀ φ ∈ S, φ.eval E Empty.elim Fin.elim0 := by
    intro φ hφ
    exact (eval_pure φ).1 (hr (Or.inl ⟨φ,hφ,rfl⟩))
  have he : Extensional E := by
    simpa [extensionalitySentence,Fml.eval,Atom.eval,Fin.snoc,Extensional] using hS _ hcore.1
  let hp := (eval_pairingSentence (E := E)).1 (hS _ hcore.2.1)
  let j : M ≃ M := Equiv.ofBijective (shift (C := Empty) M)
    ((eval_bijectiveAx).1 (hr (Or.inr (by simp))))
  have hj : ∀ x y, E (j x) (j y) ↔ E x y :=
    fun x y => ((eval_automorphismAx).1 (hr (Or.inr (by simp))) x y).symm
  have hc := hr (Or.inr (by simp : cardinalAx cmp ∈ ({bijectiveAx,automorphismAx,cardinalAx cmp} : Set (lang Empty).Sentence)))
  rw [ExactFO.sentence_eval] at hc
  simp only [cardinalAx,sat_ex,sat_inf,sat_mem,sat_scottFO hp he,sat_powerFO,val_v,val_f] at hc
  have hsc : ScottShift hp (fun x y => cmp.eval E Empty.elim ![x,y]) j := by
    simpa [ScottShift,E,j,Fin.snoc] using hc
  obtain ⟨H,hH⟩ := NF_from_shift he ((eval_powerSetSentence E).1 (hS _ hcore.2.2.1))
    hp (pureSeparation_of_axioms S hcore.2.2.2 hS) j hj _ hsc
  exact ⟨M,inferInstance,E,hS,H,hH⟩

/-- Actual pure NF signature: equality is logical, membership is the sole
nonlogical symbol, and there is no j or other function symbol. -/
def NFLanguage : Language where
  Functions := fun _ => Empty
  Relations := RelationSymbol

def nfStructure {D : Type} (R : D → D → Prop) : NFLanguage.Structure D where
  funMap := fun f => f.elim
  RelMap := fun r => by cases r with | membership => exact fun v => R (v 0) (v 1)

def nfAtom {n : ℕ} : Atom Empty n → NFLanguage.Term (Empty ⊕ Fin n)
  | .var i => .var (.inr i)
  | .constant c => c.elim

def nfFormula : {n : ℕ} → Fml Empty n → NFLanguage.BoundedFormula Empty n
  | _, .bot => .falsum
  | _, .equal a b => .equal (nfAtom a) (nfAtom b)
  | _, .mem a b => .rel RelationSymbol.membership ![nfAtom a,nfAtom b]
  | _, .imp φ ψ => .imp (nfFormula φ) (nfFormula ψ)
  | _, .all φ => .all (nfFormula φ)

theorem nfFormula_realize {D : Type} (R : D → D → Prop) {n : ℕ}
    (φ : Fml Empty n) (v : Fin n → D) :
    @BoundedFormula.Realize NFLanguage D (nfStructure R) Empty n (nfFormula φ) Empty.elim v ↔
      φ.eval R Empty.elim v := by
  letI := nfStructure R
  have ha {k : ℕ} (w : Fin k → D) (a : Atom Empty k) : (nfAtom a).realize (Sum.elim Empty.elim w) = a.eval Empty.elim w := by
    cases a with
    | var => rfl
    | constant c => exact c.elim
  induction φ with
  | bot => rfl
  | equal a b => simp [nfFormula,BoundedFormula.Realize,Fml.eval,ha]
  | mem a b =>
    change R ((nfAtom a).realize (Sum.elim Empty.elim v)) ((nfAtom b).realize (Sum.elim Empty.elim v)) ↔ _
    rw [ha v,ha v]; rfl
  | imp a b iha ihb => exact imp_congr (iha v) (ihb v)
  | all a ih => exact forall_congr' (fun x => ih (Fin.snoc v x))

def compOpen {n : ℕ} (φ : Fml Empty (n+1)) : Fml Empty n :=
  .ex (.all (.iff'
    (.mem (.var (Fin.last (n+1))) (.var (Fin.last n).castSucc))
    (φ.rename (Fin.lastCases (Fin.last (n+1)) (fun i => i.castSucc.castSucc)))))

def compSentence {n : ℕ} (φ : Fml Empty (n+1)) : Fml Empty 0 := closeAll (compOpen φ)

theorem eval_compOpen {D : Type} (R : D → D → Prop) {n : ℕ}
    (φ : Fml Empty (n+1)) (w : Fin n → D) :
    (compOpen φ).eval R Empty.elim w ↔
      ∃ a, ∀ x, R x a ↔ φ.eval R Empty.elim (Fin.snoc w x) := by
  simp only [compOpen,Fml.eval_ex,Fml.eval,Fml.eval_iff',Atom.eval,Fin.snoc_last,
    Fin.snoc_castSucc,Fml.eval_rename]
  have hv (a x : D) : Fin.snoc (Fin.snoc w a) x ∘
    Fin.lastCases (Fin.last (n+1)) (fun i : Fin n => i.castSucc.castSucc) = Fin.snoc w x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  simp only [hv]

inductive NFAxiom : Fml Empty 0 → Prop where
  | ext : NFAxiom extensionalitySentence
  | comp {n : ℕ} (φ : Fml Empty (n+1)) (h : ∃ ρ, Typed none φ ρ) :
      NFAxiom (compSentence φ)

def NFTheory : NFLanguage.Theory := nfFormula '' {σ | NFAxiom σ}

theorem nf_satisfiable {D : Type} {R : D → D → Prop} (h : NFModel R) : NFTheory.IsSatisfiable := by
  letI := h.nonempty
  letI := nfStructure R
  have hh (σ : Fml Empty 0) (hs : NFAxiom σ) : σ.eval R Empty.elim Fin.elim0 := by
    cases hs with
    | ext => simpa [extensionalitySentence,Fml.eval,Atom.eval,Fin.snoc,Extensional] using h.extensionality
    | comp φ hφ => exact (eval_closeAll _).2 (fun w => (eval_compOpen R φ w).2 (h.comprehension _ φ hφ w))
  haveI : D ⊨ NFTheory := ⟨by
    rintro _ ⟨σ,hs,rfl⟩
    have hv : (default : Fin 0 → D) = Fin.elim0 := by funext i; exact i.elim0
    have he : (default : Empty → D) = Empty.elim := by funext e; exact e.elim
    rw [Sentence.Realize,Formula.Realize,he,hv]
    exact (nfFormula_realize R σ Fin.elim0).2 (hh σ hs)⟩
  exact Theory.Model.isSatisfiable D

/-- Exact full NF relative satisfiability from an arbitrary pure base
containing the four used axiom groups, with the unchanged Boffa shift. -/
theorem BoffaOver_to_NF (S : Set (Fml Empty 0)) (cmp : Fml Empty 2)
    (hcore : Core S) (h : (BoffaOver S cmp).IsSatisfiable) : NFTheory.IsSatisfiable := by
  obtain ⟨M,hM,E,_,H,hH⟩ := from_boffa_over S cmp hcore h
  exact nf_satisfiable hH

end StrictHomogeneity.WeakBoffa
#print axioms StrictHomogeneity.WeakBoffa.BoffaOver_to_NF

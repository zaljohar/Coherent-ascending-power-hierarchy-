import StrictHomogeneity.Endpoints

namespace StrictHomogeneity
namespace DefinableMaps

/-- A pure-membership formula with finitely many internal set parameters.
No external automorphism symbol is present. -/
def Def {M : Type} (E : M → M → Prop) {n : ℕ} (P : (Fin n → M) → Prop) : Prop :=
  ∃ φ : Fml M n, ∀ v, φ.eval E id v ↔ P v

variable {M : Type} {E : M → M → Prop}

theorem def_congr {n} {P Q : (Fin n → M) → Prop} (h : Def E P)
    (hh : ∀ v, P v ↔ Q v) : Def E Q := by
  obtain ⟨φ,hφ⟩ := h
  exact ⟨φ, fun v => (hφ v).trans (hh v)⟩

theorem def_eq {n} (a b : Atom M n) :
    Def E (fun v => a.eval id v = b.eval id v) := ⟨.equal a b, fun _ => Iff.rfl⟩
theorem def_mem {n} (a b : Atom M n) :
    Def E (fun v => E (a.eval id v) (b.eval id v)) := ⟨.mem a b, fun _ => Iff.rfl⟩

theorem def_and {n} {P Q : (Fin n → M) → Prop} (hP : Def E P) (hQ : Def E Q) :
    Def E (fun v => P v ∧ Q v) := by
  obtain ⟨φ,hφ⟩ := hP
  obtain ⟨ψ,hψ⟩ := hQ
  exact ⟨φ.conj ψ, fun v => (Fml.eval_conj ..).trans (and_congr (hφ v) (hψ v))⟩

theorem def_not {n} {P : (Fin n → M) → Prop} (hP : Def E P) :
    Def E (fun v => ¬ P v) := by
  obtain ⟨φ,hφ⟩ := hP
  exact ⟨φ.neg, fun v => not_congr (hφ v)⟩

theorem def_or {n} {P Q : (Fin n → M) → Prop} (hP : Def E P) (hQ : Def E Q) :
    Def E (fun v => P v ∨ Q v) := by
  classical
  exact def_congr (def_not (def_and (def_not hP) (def_not hQ))) (by tauto)

theorem def_imp {n} {P Q : (Fin n → M) → Prop} (hP : Def E P) (hQ : Def E Q) :
    Def E (fun v => P v → Q v) := by
  obtain ⟨φ,hφ⟩ := hP
  obtain ⟨ψ,hψ⟩ := hQ
  exact ⟨.imp φ ψ, fun v => imp_congr (hφ v) (hψ v)⟩

theorem def_iff {n} {P Q : (Fin n → M) → Prop} (hP : Def E P) (hQ : Def E Q) :
    Def E (fun v => (P v ↔ Q v)) :=
  def_congr (def_and (def_imp hP hQ) (def_imp hQ hP)) (by tauto)

theorem def_all {n} {P : (Fin (n+1) → M) → Prop} (h : Def E P) :
    Def E (fun v => ∀ a, P (Fin.snoc v a)) := by
  obtain ⟨φ,hφ⟩ := h
  exact ⟨.all φ, fun v => forall_congr' (fun a => hφ _)⟩

theorem def_ex {n} {P : (Fin (n+1) → M) → Prop} (h : Def E P) :
    Def E (fun v => ∃ a, P (Fin.snoc v a)) := by
  obtain ⟨φ,hφ⟩ := h
  exact ⟨φ.ex, fun v => (Fml.eval_ex ..).trans (exists_congr (fun a => hφ _))⟩

/-- Substitution of variables or internal parameters for free variables. -/
def substAtom {n m : ℕ} (s : Fin n → Atom M m) : Atom M n → Atom M m
  | .var i => s i
  | .constant c => .constant c

def substExtend {n m : ℕ} (s : Fin n → Atom M m) :
    Fin (n+1) → Atom M (m+1) :=
  Fin.lastCases (.var (Fin.last m)) (fun i => (s i).rename Fin.castSucc)

def substFml : {n m : ℕ} → Fml M n → (Fin n → Atom M m) → Fml M m
  | _, _, .bot, _ => .bot
  | _, _, .equal a b, s => .equal (substAtom s a) (substAtom s b)
  | _, _, .mem a b, s => .mem (substAtom s a) (substAtom s b)
  | _, _, .imp φ ψ, s => .imp (substFml φ s) (substFml ψ s)
  | _, _, .all φ, s => .all (substFml φ (substExtend s))

theorem eval_substAtom {n m : ℕ} (a : Atom M n) (s : Fin n → Atom M m) (v : Fin m → M) :
    (substAtom s a).eval id v = a.eval id (fun i => (s i).eval id v) := by cases a <;> rfl

theorem eval_substFml {n m : ℕ} (φ : Fml M n) (s : Fin n → Atom M m) (v : Fin m → M) :
    (substFml φ s).eval E id v ↔ φ.eval E id (fun i => (s i).eval id v) := by
  induction φ generalizing m with
  | bot => rfl
  | equal a b => simp [substFml, Fml.eval, eval_substAtom]
  | mem a b => simp [substFml, Fml.eval, eval_substAtom]
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ s v) (ihψ s v)
  | all φ ih =>
      simp only [substFml, Fml.eval]
      apply forall_congr'
      intro a
      rw [ih]
      have hh : (fun i => (substExtend s i).eval id (Fin.snoc v a)) =
          Fin.snoc (fun i => (s i).eval id v) a := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [substExtend, Atom.eval]
        · cases hsj : s j <;> simp [substExtend, hsj, Atom.rename, Atom.eval]
      rw [hh]

theorem def_subst {n m : ℕ} {P : (Fin n → M) → Prop} (h : Def E P)
    (s : Fin n → Atom M m) :
    Def E (fun v => P (fun i => (s i).eval id v)) := by
  obtain ⟨φ,hφ⟩ := h
  exact ⟨substFml φ s, fun v => (eval_substFml φ s v).trans (hφ _)⟩

def DefRel (E : M → M → Prop) (R : M → M → Prop) : Prop :=
  Def E (fun v : Fin 2 → M => R (v 0) (v 1))

def DefMap (E : M → M → Prop) (f : M → M) : Prop :=
  DefRel E (fun x y => f x = y)

theorem def_rel_apply {R : M → M → Prop} (h : DefRel E R) {n : ℕ} (a b : Atom M n) :
    Def E (fun v => R (a.eval id v) (b.eval id v)) := by
  simpa using def_subst h ![a,b]

theorem def_inverse {p : M ≃ M} (hp : DefMap E p) : DefMap E p.symm :=
  def_congr (def_rel_apply hp (.var 1) (.var 0))
    (fun v => by
      change p (v 1) = v 0 ↔ p.symm (v 0) = v 1
      constructor
      · intro h
        rw [← h, p.symm_apply_apply]
      · intro h
        rw [← h, p.apply_symm_apply])

/-- Relational, functional Replacement with finitely many internal parameters.
This is precisely the usual semantic parameter schema; a formula cannot name j. -/
def ParamReplacement (E : M → M → Prop) : Prop :=
  ∀ φ : Fml M 2, (∀ x, ∃! y, φ.eval E id ![x,y]) →
    ∀ a, ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ φ.eval E id ![x,y]

theorem image_exists (hr : ParamReplacement E) {p : M → M} (hd : DefMap E p) (a : M) :
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ p x = y := by
  obtain ⟨φ,hφ⟩ := hd
  have hφ' (x y : M) := hφ ![x,y]
  have hf : ∀ x, ∃! y, φ.eval E id ![x,y] := by
    intro x
    refine ⟨p x, (hφ' x _).2 rfl, fun y hy => ?_⟩
    exact ((hφ' x y).1 hy).symm
  obtain ⟨b,hb⟩ := hr φ hf a
  exact ⟨b, fun y => (hb y).trans (exists_congr fun x => and_congr_right fun _ => hφ' x y)⟩

/-- A definable permutation has a definable permutation of all its set images.
Only pure Replacement and Extensionality are used. -/
theorem lift_exists (he : Extensional E) (hr : ParamReplacement E)
    (p : M ≃ M) (hd : DefMap E p) :
    ∃ q : M ≃ M, DefMap E q ∧ ∀ x y, E (p x) (q y) ↔ E x y := by
  classical
  let q : M → M := fun a => Classical.choose (image_exists hr hd a)
  have hq (a y : M) : E y (q a) ↔ ∃ x, E x a ∧ p x = y :=
    Classical.choose_spec (image_exists hr hd a) y
  let r : M → M := fun a => Classical.choose (image_exists hr (def_inverse hd) a)
  have hr' (a y : M) : E y (r a) ↔ ∃ x, E x a ∧ p.symm x = y :=
    Classical.choose_spec (image_exists hr (def_inverse hd) a) y
  have hm (x a : M) : E (p x) (q a) ↔ E x a := by simp [hq]
  have hm' (x a : M) : E (p.symm x) (r a) ↔ E x a := by simp [hr']
  have hl (a : M) : r (q a) = a := by
    apply he
    intro x
    simpa using (hm' (p x) (q a)).trans (hm x a)
  have hright (a : M) : q (r a) = a := by
    apply he
    intro x
    simpa using (hm (p.symm x) (r a)).trans (hm' x a)
  let Q : M ≃ M := ⟨q,r,hl,hright⟩
  refine ⟨Q, ?_, hm⟩
  -- graph: ∀z (z∈b ↔ ∃x (x∈a ∧ p(x)=z))
  apply def_congr (def_all (def_iff (def_mem (.var 2) (.var 1))
    (def_ex (def_and (def_mem (.var 3) (.var 0))
      (def_rel_apply hd (.var 3) (.var 2)))))) 
  intro v
  change (∀ z, E z (v 1) ↔ ∃ x, E x (v 0) ∧ p x = z) ↔ q (v 0) = v 1
  constructor
  · intro h
    exact he _ _ (fun z => (hq _ _).trans (h z).symm)
  · rintro h z
    rw [← h]
    exact hq _ _

def liftSystem (he : Extensional E) (hr : ParamReplacement E) : LiftSystem E where
  admitted := fun p => DefMap E p
  lift := lift_exists he hr

end DefinableMaps
end StrictHomogeneity

#print axioms StrictHomogeneity.DefinableMaps.lift_exists

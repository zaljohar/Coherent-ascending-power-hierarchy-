import StrictHomogeneity.BoffaPermutations

namespace StrictHomogeneity

/-- Membership in the k-fold powerset of b, expressed WITHOUT powerset terms. -/
def memIter : {n : ℕ} → ℕ → Fin n → Fin n → Fml Empty n
  | _, 0, x, b => .mem (.var x) (.var b)
  | n, k+1, x, b => .all (.imp (.mem (.var (Fin.last n)) (.var x.castSucc))
      (memIter k (Fin.last n) b.castSucc))

theorem typed_memIter (k : ℕ) : ∀ {n} (x b : Fin n) (ρ : Fin n → ℤ),
    ρ x + 1 = ρ b + k → Typed none (memIter k x b) ρ := by
  induction k with
  | zero =>
      intro n x b ρ h
      simp [memIter, Typed] at *
      omega
  | succ k ih =>
      intro n x b ρ h
      refine ⟨ρ x - 1, trivial, ?_, ?_⟩
      · simp [Typed]
      · apply ih
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        omega

theorem eval_memIter {M : Type} {E : M → M → Prop} (B : ℕ → M)
    (hB : ∀ k, IsPowerSet E (B (k+1)) (B k)) :
    ∀ k {n} (x b : Fin n) (v : Fin n → M), v b = B 0 →
      (Fml.eval E Empty.elim (memIter k x b) v ↔ E (v x) (B k)) := by
  intro k
  induction k with
  | zero =>
      intro n x b v h
      simp [memIter, Fml.eval, Atom.eval, h]
  | succ k ih =>
      intro n x b v h
      simp only [memIter, Fml.eval, Atom.eval, Fin.snoc_last, Fin.snoc_castSucc]
      rw [hB]
      exact forall_congr' (fun a => imp_congr_right (fun _ =>
        by simpa using ih (Fin.last n) b.castSucc (Fin.snoc v a) (by simpa using h)))

/-- TST syntax with explicit sort annotations on all quantifiers.
The free-variable sort assignment is intrinsic to the syntax. -/
inductive TypedFml : {n : ℕ} → (Fin n → ℕ) → Type
  | bot : TypedFml ρ
  | eq (i j : Fin n) (h : ρ i = ρ j) : TypedFml ρ
  | mem (i j : Fin n) (h : ρ j = ρ i + 1) : TypedFml ρ
  | imp : TypedFml ρ → TypedFml ρ → TypedFml ρ
  | all (k : ℕ) : TypedFml (Fin.snoc ρ k) → TypedFml ρ

namespace TypedFml

def relativize : {n : ℕ} → {ρ : Fin n → ℕ} → TypedFml ρ → Fml Empty (n+1)
  | _, _, .bot => .bot
  | _, _, .eq i j _ => .equal (.var i.succ) (.var j.succ)
  | _, _, .mem i j _ => .mem (.var i.succ) (.var j.succ)
  | _, _, .imp φ ψ => .imp φ.relativize ψ.relativize
  | n, _, .all k φ => .all (.imp (memIter k (Fin.last (n+1)) 0) φ.relativize)

/-- The relativization is in the PURE membership language and stratified. -/
theorem relativize_typed {ρ : Fin n → ℕ} (φ : TypedFml ρ) :
    Typed none φ.relativize (Fin.cons (1 : ℤ) (fun i => (ρ i : ℤ))) := by
  induction φ with
  | bot => trivial
  | eq i j h => simpa [relativize, Typed] using congrArg Int.ofNat h
  | mem i j h => simp [relativize, Typed]; omega
  | imp φ ψ ihφ ihψ => exact ⟨ihφ, ihψ⟩
  | @all n ρ k φ ih =>
      refine ⟨(k : ℤ), trivial, ?_, ?_⟩
      · apply typed_memIter
        simp [add_comm]
      · have h : Fin.snoc (α := fun _ => ℤ) (Fin.cons (1 : ℤ) (fun i => (ρ i : ℤ))) (k : ℤ) =
          Fin.cons (α := fun _ => ℤ) 1 (fun i => ((Fin.snoc (α := fun _ => ℕ) ρ k i : ℕ) : ℤ)) := by
          rw [← Fin.cons_snoc_eq_snoc_cons]
          congr 1
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        simpa only [h] using ih

def sat {M : Type} (E : M → M → Prop) (B : ℕ → M) :
    {n : ℕ} → {ρ : Fin n → ℕ} → TypedFml ρ → (Fin n → M) → Prop
  | _, _, .bot, _ => False
  | _, _, .eq i j _, v => v i = v j
  | _, _, .mem i j _, v => E (v i) (v j)
  | _, _, .imp φ ψ, v => sat E B φ v → sat E B ψ v
  | _, _, .all k φ, v => ∀ a, E a (B k) → sat E B φ (Fin.snoc v a)

theorem relativize_eval {M : Type} {E : M → M → Prop} (B : ℕ → M)
    (hB : ∀ k, IsPowerSet E (B (k+1)) (B k)) {ρ : Fin n → ℕ}
    (φ : TypedFml ρ) (v : Fin n → M) :
    φ.relativize.eval E Empty.elim (Fin.cons (B 0) v) ↔ sat E B φ v := by
  induction φ with
  | bot => rfl
  | eq => simp [relativize, sat, Fml.eval, Atom.eval]
  | mem => simp [relativize, sat, Fml.eval, Atom.eval]
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ v) (ihψ v)
  | @all n ρ k φ ih =>
      simp only [relativize, Fml.eval, sat]
      have hv (a : M) : Fin.snoc (α := fun _ => M) (Fin.cons (B 0) v) a =
          Fin.cons (α := fun _ => M) (B 0) (Fin.snoc v a) := by
        exact (Fin.cons_snoc_eq_snoc_cons (B 0) v a).symm
      apply forall_congr'
      intro a
      apply imp_congr
      · have hh := eval_memIter B hB k (Fin.last (n+1)) 0
          (Fin.snoc (α := fun _ => M) (Fin.cons (B 0) v) a) (by simp [Fin.snoc])
        simpa using hh
      · rw [hv]
        exact ih (Fin.snoc v a)

/-- Any closed typed sentence has the same truth in powerset towers based
at two homogeneous adjacent objects. This is the ambiguity schema. -/
theorem ambiguity {M : Type} {E : M → M → Prop} {A : ℕ → M}
    (hH : Homogeneous E A Stratified) (B : ℕ → M)
    (hB : ∀ k, IsPowerSet E (B (k+1)) (B k))
    (h0 : B 0 = A 1) (h1 : B 1 = A 0)
    (φ : TypedFml (Fin.elim0 : Fin 0 → ℕ)) :
    sat E B φ Fin.elim0 ↔ sat E (fun k => B (k+1)) φ Fin.elim0 := by
  have ht : Stratified φ.relativize := ⟨_, φ.relativize_typed⟩
  have h := hH φ.relativize ht 0
  have hv (a : M) : Fin.cons a (Fin.elim0 : Fin 0 → M) = fun _ : Fin 1 => a := by
    funext i
    fin_cases i
    rfl
  have hleft := φ.relativize_eval B hB Fin.elim0
  have hright := φ.relativize_eval (fun k => B (k+1))
    (fun k => hB (k+1)) Fin.elim0
  rw [hv, h0] at hleft
  rw [hv, h1] at hright
  exact hleft.symm.trans (h.symm.trans hright)

end TypedFml
end StrictHomogeneity

#print axioms StrictHomogeneity.TypedFml.ambiguity

namespace StrictHomogeneity

/-- Semantic instance of ordinary Separation, limited to genuine formulas
in the original pure language. -/
def PureSeparation {M : Type} (E : M → M → Prop) : Prop :=
  ∀ n (φ : Fml Empty (n+1)) (a : M) (v : Fin n → M),
    ∃ b, ∀ x, E x b ↔ E x a ∧ φ.eval E Empty.elim (Fin.snoc v x)

namespace TypedFml
theorem typed_comprehension {M : Type} {E : M → M → Prop}
    (sep : PureSeparation E) (B : ℕ → M)
    (hB : ∀ k, IsPowerSet E (B (k+1)) (B k))
    {ρ : Fin n → ℕ} {k : ℕ} (φ : TypedFml (Fin.snoc ρ k)) (v : Fin n → M) :
    ∃ b, E b (B (k+1)) ∧ ∀ x, E x (B k) →
      (E x b ↔ sat E B φ (Fin.snoc v x)) := by
  obtain ⟨b, hb⟩ := sep (n+1) φ.relativize (B k) (Fin.cons (B 0) v)
  refine ⟨b, (hB k b).2 (fun x hx => (hb x).1 hx |>.1), fun x hx => ?_⟩
  rw [hb x, ← Fin.cons_snoc_eq_snoc_cons, relativize_eval B hB]
  exact ⟨And.right, fun h => ⟨hx, h⟩⟩

theorem typed_extensionality {M : Type} {E : M → M → Prop}
    (he : Extensional E) (B : ℕ → M)
    (hB : ∀ k, IsPowerSet E (B (k+1)) (B k))
    (k : ℕ) (a b : M) (ha : E a (B (k+1))) (hb : E b (B (k+1)))
    (h : ∀ x, E x (B k) → (E x a ↔ E x b)) : a = b := by
  apply he
  intro x
  constructor
  · intro hx
    exact (h x ((hB k a).1 ha x hx)).1 hx
  · intro hx
    exact (h x ((hB k b).1 hb x hx)).2 hx

/-- Complete semantic typed tower endpoint (comprehension, extensionality,
nonempty types, and ambiguity); Specker's separate model theorem is not
invoked here. -/
structure AmbiguousTower {M : Type} (E : M → M → Prop) where
  B : ℕ → M
  inhabited : ∀ k, ∃ x, E x (B k)
  powers : ∀ k, IsPowerSet E (B (k+1)) (B k)
  ext : ∀ k a b, E a (B (k+1)) → E b (B (k+1)) →
      (∀ x, E x (B k) → (E x a ↔ E x b)) → a = b
  comp : ∀ n (ρ : Fin n → ℕ) k (φ : TypedFml (Fin.snoc ρ k)) (v : Fin n → M),
      ∃ b, E b (B (k+1)) ∧ ∀ x, E x (B k) →
        (E x b ↔ sat E B φ (Fin.snoc v x))
  amb : ∀ φ : TypedFml (Fin.elim0 : Fin 0 → ℕ),
      sat E B φ Fin.elim0 ↔ sat E (fun k => B (k+1)) φ Fin.elim0

noncomputable def homogeneous_to_ambiguousTower {M : Type} {E : M → M → Prop}
    (A : ℕ → M) (hA : Tower E A) (hH : Homogeneous E A Stratified)
    (hp : HasPowerSets E) (he : Extensional E)
    (sep : PureSeparation E) (empty : M) (hempty : ∀ x, ¬ E x empty) :
    AmbiguousTower E := by
  classical
  let P : M → M := fun a => Classical.choose (hp a)
  have hP (a : M) : IsPowerSet E (P a) a := Classical.choose_spec (hp a)
  let B : ℕ → M := fun k => (P^[k]) (A 1)
  have h0 : B 0 = A 1 := rfl
  have hB (k : ℕ) : IsPowerSet E (B (k+1)) (B k) := by
    change IsPowerSet E ((P^[k+1]) (A 1)) ((P^[k]) (A 1))
    rw [Function.iterate_succ_apply']
    exact hP _
  have h1 : B 1 = A 0 := he _ _ (fun z => (hB 0 z).trans ((hA 0 z).symm))
  have hinh (k : ℕ) : E empty (B k) := by
    cases k with
    | zero =>
        rw [h0]
        exact (hA 1 empty).2 (fun x hx => (hempty x hx).elim)
    | succ k => exact (hB k empty).2 (fun x hx => (hempty x hx).elim)
  exact ⟨B, fun k => ⟨empty, hinh k⟩, hB,
    typed_extensionality he B hB,
    fun _ _ _ => typed_comprehension sep B hB,
    ambiguity hH B hB h0 h1⟩

end TypedFml
end StrictHomogeneity

#print axioms StrictHomogeneity.TypedFml.homogeneous_to_ambiguousTower

import StrictHomogeneity.ScottBridge

namespace StrictHomogeneity
namespace DefinableMaps

variable {M : Type} {E : M → M → Prop}

noncomputable def atomConsts [DecidableEq M] {n : ℕ} : Atom M n → Finset M
  | .var _ => ∅
  | .constant c => {c}

noncomputable def fmlConsts [DecidableEq M] : {n : ℕ} → Fml M n → Finset M
  | _, .bot => ∅
  | _, .equal a b => atomConsts a ∪ atomConsts b
  | _, .mem a b => atomConsts a ∪ atomConsts b
  | _, .imp φ ψ => fmlConsts φ ∪ fmlConsts ψ
  | _, .all φ => fmlConsts φ

def eraseAtom {n m : ℕ} (s : Fin n → Fin m) (t : M → Fin m) : Atom M n → Atom Empty m
  | .var i => .var (s i)
  | .constant c => .var (t c)

def eraseFml : {n m : ℕ} → Fml M n → (Fin n → Fin m) → (M → Fin m) → Fml Empty m
  | _, _, .bot, _, _ => .bot
  | _, _, .equal a b, s,t => .equal (eraseAtom s t a) (eraseAtom s t b)
  | _, _, .mem a b, s,t => .mem (eraseAtom s t a) (eraseAtom s t b)
  | _, _, .imp φ ψ, s,t => .imp (eraseFml φ s t) (eraseFml ψ s t)
  | _, _, .all φ, s,t => .all (eraseFml φ (extend s) (fun c => (t c).castSucc))

theorem eraseAtom_eval [DecidableEq M] {n m : ℕ} (a : Atom M n)
    (s : Fin n → Fin m) (t : M → Fin m) (v : Fin m → M)
    (h : ∀ c ∈ atomConsts a, v (t c) = c) :
    (eraseAtom s t a).eval Empty.elim v = a.eval id (v ∘ s) := by
  cases a with
  | var i => rfl
  | constant c => exact h c (by simp [atomConsts])

theorem eraseFml_eval [DecidableEq M] {n m : ℕ} (φ : Fml M n)
    (s : Fin n → Fin m) (t : M → Fin m) (v : Fin m → M)
    (h : ∀ c ∈ fmlConsts φ, v (t c) = c) :
    (eraseFml φ s t).eval E Empty.elim v ↔ φ.eval E id (v ∘ s) := by
  induction φ generalizing m with
  | bot => rfl
  | equal a b =>
      simp only [eraseFml, Fml.eval]
      rw [eraseAtom_eval a s t v (fun c hc => h c (Finset.mem_union_left _ hc)),
          eraseAtom_eval b s t v (fun c hc => h c (Finset.mem_union_right _ hc))]
  | mem a b =>
      simp only [eraseFml, Fml.eval]
      rw [eraseAtom_eval a s t v (fun c hc => h c (Finset.mem_union_left _ hc)),
          eraseAtom_eval b s t v (fun c hc => h c (Finset.mem_union_right _ hc))]
  | imp φ ψ ihφ ihψ =>
      exact imp_congr (ihφ s t v (fun c hc => h c (Finset.mem_union_left _ hc)))
        (ihψ s t v (fun c hc => h c (Finset.mem_union_right _ hc)))
  | all φ ih =>
      simp only [eraseFml, Fml.eval]
      apply forall_congr'
      intro x
      rw [ih (extend s) (fun c => (t c).castSucc) (Fin.snoc v x) (fun c hc => by simpa using h c hc)]
      rw [snoc_comp_extend]

/-- Every finite formula with internally named parameters is obtained from
a pure formula with finitely many additional free variables. -/
theorem eliminate_params [Nonempty M] (φ : Fml M 2) :
    ∃ (k : ℕ) (ψ : Fml Empty (k+2)) (p : Fin k → M), ∀ x y,
      ψ.eval E Empty.elim (Fin.snoc (Fin.snoc p x) y) ↔ φ.eval E id ![x,y] := by
  classical
  let d : M := Classical.choice inferInstance
  let A : Finset M := insert d (fmlConsts φ)
  let e : {x // x ∈ A} ≃ Fin (Fintype.card {x // x ∈ A}) := Fintype.equivFin _
  let k := Fintype.card {x // x ∈ A}
  let p : Fin k → M := fun i => (e.symm i).val
  let t : M → Fin k := fun c =>
    if hc : c ∈ A then e ⟨c,hc⟩ else e ⟨d,Finset.mem_insert_self _ _⟩
  let s : Fin 2 → Fin (k+2) := ![(Fin.last k).castSucc, Fin.last (k+1)]
  let ψ := eraseFml φ s (fun c => (t c).castSucc.castSucc)
  refine ⟨k,ψ,p,fun x y => ?_⟩
  have ht (c : M) (hc : c ∈ fmlConsts φ) :
      p (t c) = c := by
    have hA : c ∈ A := Finset.mem_insert_of_mem hc
    simp [p,t,hA]
  have hh := eraseFml_eval (E := E) φ s (fun c => (t c).castSucc.castSucc)
    (Fin.snoc (Fin.snoc p x) y) (fun c hc => by simpa using ht c hc)
  have hv : Fin.snoc (Fin.snoc p x) y ∘ s = ![x,y] := by
    funext i; fin_cases i <;> simp [s]
  exact hh.trans (by rw [hv])

/-- Full pure Replacement with arbitrary finite parameter assignments.
Global functionality is sufficient for this weaker, standard instance
of the ZF schema. -/
def PureReplacement (E : M → M → Prop) : Prop :=
  ∀ k (ψ : Fml Empty (k+2)) (p : Fin k → M),
    (∀ x, ∃! y, ψ.eval E Empty.elim (Fin.snoc (Fin.snoc p x) y)) →
    ∀ a, ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ ψ.eval E Empty.elim (Fin.snoc (Fin.snoc p x) y)

theorem paramReplacement_of_pure [Nonempty M] (hr : PureReplacement E) :
    ParamReplacement E := by
  intro φ hf a
  obtain ⟨k,ψ,p,hψ⟩ := eliminate_params (E := E) φ
  have hu (x : M) : ∃! y, ψ.eval E Empty.elim (Fin.snoc (Fin.snoc p x) y) := by
    obtain ⟨y,hy,huniq⟩ := hf x
    exact ⟨y,(hψ _ _).2 hy,fun z hz => huniq z ((hψ _ _).1 hz)⟩
  obtain ⟨b,hb⟩ := hr k ψ p hu a
  exact ⟨b,fun y => (hb y).trans (exists_congr fun x => and_congr_right fun _ => hψ x y)⟩

end DefinableMaps
end StrictHomogeneity

#print axioms StrictHomogeneity.DefinableMaps.paramReplacement_of_pure

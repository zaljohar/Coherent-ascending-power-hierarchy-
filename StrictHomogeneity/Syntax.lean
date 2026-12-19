import Mathlib.ModelTheory.Satisfiability
import Mathlib.Tactic

/-!
Pure first-order syntax with equality and membership. `C` is the type of
constant symbols; the parameter-free language uses `C = Empty`. Contexts use
`Fin n`; a quantifier appends its variable. Consequently names cannot be
captured or accidentally reused at different types.
-/

namespace StrictHomogeneity

inductive Atom (C : Type) (n : ℕ) where
  | var : Fin n → Atom C n
  | constant : C → Atom C n

inductive Fml (C : Type) : ℕ → Type where
  | bot {n} : Fml C n
  | equal {n} : Atom C n → Atom C n → Fml C n
  | mem {n} : Atom C n → Atom C n → Fml C n
  | imp {n} : Fml C n → Fml C n → Fml C n
  | all {n} : Fml C (n + 1) → Fml C n

namespace Atom

def eval {M : Type*} (A : C → M) (v : Fin n → M) : Atom C n → M
  | .var i => v i
  | .constant c => A c

def rename (f : Fin n → Fin m) : Atom C n → Atom C m
  | .var i => .var (f i)
  | .constant c => .constant c

def mapConsts (f : C → D) : Atom C n → Atom D n
  | .var i => .var i
  | .constant c => .constant (f c)

@[simp] theorem eval_rename {M : Type*} (A : C → M) (v : Fin m → M)
    (f : Fin n → Fin m) (t : Atom C n) :
    (t.rename f).eval A v = t.eval A (v ∘ f) := by cases t <;> rfl

@[simp] theorem eval_mapConsts {M : Type*} (A : D → M) (v : Fin n → M)
    (f : C → D) (t : Atom C n) :
    (t.mapConsts f).eval A v = t.eval (A ∘ f) v := by cases t <;> rfl

def level (ρ : Fin n → ℤ) : Atom Empty n → ℤ
  | .var i => ρ i
  | .constant c => Empty.elim c

@[simp] theorem level_var (ρ : Fin n → ℤ) (i : Fin n) :
    level ρ (.var i) = ρ i := rfl

@[simp] theorem level_rename (t : Atom Empty n) (f : Fin n → Fin m)
    (ρ : Fin m → ℤ) : level ρ (t.rename f) = level (ρ ∘ f) t := by
  cases t with
  | var => rfl
  | constant c => exact Empty.elim c

end Atom

def extend (f : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.lastCases (Fin.last m) (fun i => (f i).castSucc)

@[simp] theorem extend_last (f : Fin n → Fin m) :
    extend f (Fin.last n) = Fin.last m := by simp [extend]

@[simp] theorem extend_castSucc (f : Fin n → Fin m) (i : Fin n) :
    extend f i.castSucc = (f i).castSucc := by simp [extend]

@[simp] theorem snoc_comp_extend {α : Type*} (v : Fin m → α) (a : α)
    (f : Fin n → Fin m) :
    Fin.snoc v a ∘ extend f = Fin.snoc (v ∘ f) a := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

namespace Fml

def neg (φ : Fml C n) : Fml C n := .imp φ .bot
def conj (φ ψ : Fml C n) : Fml C n := neg (.imp φ (neg ψ))
def iff' (φ ψ : Fml C n) : Fml C n := conj (.imp φ ψ) (.imp ψ φ)
def ex (φ : Fml C (n + 1)) : Fml C n := neg (.all (neg φ))

def eval {M : Type*} (E : M → M → Prop) (A : C → M) :
    {n : ℕ} → Fml C n → (Fin n → M) → Prop
  | _, .bot, _ => False
  | _, .equal a b, v => a.eval A v = b.eval A v
  | _, .mem a b, v => E (a.eval A v) (b.eval A v)
  | _, .imp φ ψ, v => eval E A φ v → eval E A ψ v
  | _, .all φ, v => ∀ a, eval E A φ (Fin.snoc v a)

@[simp] theorem eval_neg {M : Type*} (E : M → M → Prop) (A : C → M)
    (φ : Fml C n) (v : Fin n → M) :
    (neg φ).eval E A v ↔ ¬φ.eval E A v := Iff.rfl

@[simp] theorem eval_conj {M : Type*} (E : M → M → Prop) (A : C → M)
    (φ ψ : Fml C n) (v : Fin n → M) :
    (conj φ ψ).eval E A v ↔ φ.eval E A v ∧ ψ.eval E A v := by
  classical
  simp [conj, eval, neg]

@[simp] theorem eval_iff' {M : Type*} (E : M → M → Prop) (A : C → M)
    (φ ψ : Fml C n) (v : Fin n → M) :
    (iff' φ ψ).eval E A v ↔ (φ.eval E A v ↔ ψ.eval E A v) := by
  simp [iff', eval, iff_def]

@[simp] theorem eval_ex {M : Type*} (E : M → M → Prop) (A : C → M)
    (φ : Fml C (n + 1)) (v : Fin n → M) :
    (ex φ).eval E A v ↔ ∃ a, φ.eval E A (Fin.snoc v a) := by
  classical
  simp [ex, eval, neg]

def rename : {n m : ℕ} → Fml C n → (Fin n → Fin m) → Fml C m
  | _, _, .bot, _ => .bot
  | _, _, .equal a b, f => .equal (a.rename f) (b.rename f)
  | _, _, .mem a b, f => .mem (a.rename f) (b.rename f)
  | _, _, .imp φ ψ, f => .imp (rename φ f) (rename ψ f)
  | _, _, .all φ, f => .all (rename φ (extend f))

@[simp] theorem eval_rename {M : Type*} (E : M → M → Prop) (A : C → M)
    {n} (φ : Fml C n) : ∀ {m} (f : Fin n → Fin m) (v : Fin m → M),
    (φ.rename f).eval E A v ↔ φ.eval E A (v ∘ f) := by
  induction φ with
  | bot => intros; rfl
  | equal a b => intros; simp [rename, eval]
  | mem a b => intros; simp [rename, eval]
  | imp φ ψ ih₁ ih₂ => intros; simp [rename, eval, ih₁, ih₂]
  | all φ ih => intros; simp [rename, eval, ih]

def mapConsts (f : C → D) : {n : ℕ} → Fml C n → Fml D n
  | _, .bot => .bot
  | _, .equal a b => .equal (a.mapConsts f) (b.mapConsts f)
  | _, .mem a b => .mem (a.mapConsts f) (b.mapConsts f)
  | _, .imp φ ψ => .imp (mapConsts f φ) (mapConsts f ψ)
  | _, .all φ => .all (mapConsts f φ)

@[simp] theorem eval_mapConsts {M : Type*} (E : M → M → Prop) (A : D → M)
    (f : C → D) {n} (φ : Fml C n) (v : Fin n → M) :
    (φ.mapConsts f).eval E A v ↔ φ.eval E (A ∘ f) v := by
  induction φ with
  | bot => rfl
  | equal => simp [mapConsts, eval]
  | mem => simp [mapConsts, eval]
  | imp _ _ ih₁ ih₂ => simp [mapConsts, eval, ih₁, ih₂]
  | all _ ih => simp [mapConsts, eval, ih]

end Fml

end StrictHomogeneity

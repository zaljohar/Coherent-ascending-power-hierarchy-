import StrictHomogeneity.Tower

namespace StrictHomogeneity

open FirstOrder Language

inductive FunctionSymbol : ℕ → Type where
  | named : ℕ → FunctionSymbol 0

inductive RelationSymbol : ℕ → Type where
  | membership : RelationSymbol 2

/-- The genuine first-order language {=, ∈, A₀, A₁, ...}. -/
def language : Language where
  Functions := FunctionSymbol
  Relations := RelationSymbol

def relation (M : Type*) [language.Structure M] (x y : M) : Prop :=
  Structure.RelMap (L := language) RelationSymbol.membership ![x, y]

def constants (M : Type*) [language.Structure M] (i : ℕ) : M :=
  Structure.funMap (L := language) (FunctionSymbol.named i) Fin.elim0

def structureOn {M : Type*} (E : M → M → Prop) (A : ℕ → M) : language.Structure M where
  funMap := fun f => by cases f with | named i => exact fun _ => A i
  RelMap := fun r => by cases r with | membership => exact fun v => E (v 0) (v 1)

@[simp] theorem relation_structureOn {M : Type*} (E : M → M → Prop) (A : ℕ → M) :
    @relation M (structureOn E A) = E := rfl

@[simp] theorem constants_structureOn {M : Type*} (E : M → M → Prop) (A : ℕ → M) :
    @constants M (structureOn E A) = A := rfl

def Atom.toFO : Atom ℕ n → language.Term (Empty ⊕ Fin n)
  | .var i => .var (.inr i)
  | .constant i => .func (FunctionSymbol.named i) Fin.elim0

def Fml.toFO : {n : ℕ} → Fml ℕ n → language.BoundedFormula Empty n
  | _, .bot => .falsum
  | _, .equal a b => .equal a.toFO b.toFO
  | _, .mem a b => .rel RelationSymbol.membership ![a.toFO, b.toFO]
  | _, .imp φ ψ => .imp φ.toFO ψ.toFO
  | _, .all φ => .all φ.toFO

@[simp] theorem Atom.realize_toFO {M : Type*} [language.Structure M]
    (t : Atom ℕ n) (v : Fin n → M) :
    t.toFO.realize (Sum.elim Empty.elim v) = t.eval (constants M) v := by
  cases t with
  | var => rfl
  | constant i =>
      simp only [Atom.toFO, Term.realize, Atom.eval, constants]
      congr 1
      funext i
      exact Fin.elim0 i

@[simp] theorem Fml.realize_toFO {M : Type*} [language.Structure M]
    {n} (φ : Fml ℕ n) (v : Fin n → M) :
    φ.toFO.Realize Empty.elim v ↔ φ.eval (relation M) (constants M) v := by
  induction φ with
  | bot => rfl
  | equal a b => simp [toFO, BoundedFormula.Realize, eval]
  | mem a b =>
      change Structure.RelMap (L := language) RelationSymbol.membership
        (fun i => (![a.toFO, b.toFO] i).realize (Sum.elim Empty.elim v)) ↔ _
      have ht : (fun i => (![a.toFO, b.toFO] i).realize (Sum.elim Empty.elim v)) =
          ![a.eval (constants M) v, b.eval (constants M) v] := by
        funext i
        fin_cases i <;> simp
      rw [ht]
      rfl
  | imp _ _ ih₁ ih₂ => simp [toFO, eval, ih₁, ih₂]
  | all _ ih => simp [toFO, eval, ih]

@[simp] theorem Fml.realize_sentence_toFO {M : Type*} [language.Structure M]
    (φ : Fml ℕ 0) :
    M ⊨ φ.toFO ↔ φ.eval (relation M) (constants M) Fin.elim0 := by
  rw [Sentence.Realize, Formula.Realize]
  have hf : (default : Empty → M) = Empty.elim := by funext e; exact Empty.elim e
  have hb : (default : Fin 0 → M) = Fin.elim0 := by funext e; exact Fin.elim0 e
  rw [hf, hb]
  exact Fml.realize_toFO (M := M) φ (Fin.elim0 : Fin 0 → M)

def compileTheory (T : Set (Fml ℕ 0)) : language.Theory := Fml.toFO '' T

def Satisfiable (T : Set (Fml ℕ 0)) : Prop := (compileTheory T).IsSatisfiable

theorem model_satisfiable {M : Type*} [Nonempty M]
    (E : M → M → Prop) (A : ℕ → M) {T : Set (Fml ℕ 0)}
    (h : ∀ φ ∈ T, φ.eval E A Fin.elim0) : Satisfiable T := by
  letI := structureOn E A
  haveI : M ⊨ compileTheory T := ⟨by
    rintro _ ⟨φ, hφ, rfl⟩
    exact (Fml.realize_sentence_toFO φ).2 (h φ hφ)⟩
  exact Theory.Model.isSatisfiable M

theorem model_realizes {T : Set (Fml ℕ 0)} (M : (compileTheory T).ModelType)
    {φ : Fml ℕ 0} (hφ : φ ∈ T) :
    φ.eval (relation M) (constants M) Fin.elim0 := by
  apply (Fml.realize_sentence_toFO φ).1
  exact Theory.realize_sentence_of_mem (compileTheory T) ⟨φ, hφ, rfl⟩

end StrictHomogeneity

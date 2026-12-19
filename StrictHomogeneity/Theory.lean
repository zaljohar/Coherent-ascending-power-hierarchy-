import StrictHomogeneity.FirstOrder

namespace StrictHomogeneity

namespace Fml

def embed (φ : Fml Empty n) : Fml ℕ n := φ.mapConsts Empty.elim

@[simp] theorem eval_embed {M : Type*} (E : M → M → Prop) (A : ℕ → M)
    (φ : Fml Empty n) (v : Fin n → M) :
    (embed φ).eval E A v ↔ φ.eval E Empty.elim v := by
  have he : A ∘ (Empty.elim : Empty → ℕ) = Empty.elim := by funext e; exact Empty.elim e
  simpa only [embed, he] using eval_mapConsts E A Empty.elim φ v

end Fml

def extensionalitySentence : Fml Empty 0 :=
  .all (.all (.imp
    (.all (Fml.iff' (.mem (.var 2) (.var 0)) (.mem (.var 2) (.var 1))))
    (.equal (.var 0) (.var 1))))

def singletonSentence : Fml Empty 0 :=
  .all (Fml.ex (.all (Fml.iff'
    (.mem (.var 2) (.var 1)) (.equal (.var 2) (.var 0)))))

def towerSentence (i : ℕ) : Fml ℕ 0 :=
  .all (Fml.iff' (.mem (.var 0) (.constant i))
    (.all (.imp (.mem (.var 1) (.var 0)) (.mem (.var 1) (.constant (i + 1))))))

/-- A closed sentence equivalent to φ(Aᵢ). No new parameter enters the template φ. -/
def atConstant (φ : Fml Empty 1) (i : ℕ) : Fml ℕ 0 :=
  .all (.imp (.equal (.var 0) (.constant i)) φ.embed)

def homogeneitySentence (φ : Fml Empty 1) (i : ℕ) : Fml ℕ 0 :=
  Fml.iff' (atConstant φ i) (atConstant φ (i + 1))

@[simp] theorem eval_extensionality {M : Type*} (E : M → M → Prop) :
    extensionalitySentence.eval E Empty.elim Fin.elim0 ↔ Extensional E := by
  simp [extensionalitySentence, Fml.eval, Atom.eval, Extensional, Fin.snoc]

@[simp] theorem eval_singleton {M : Type*} (E : M → M → Prop) :
    singletonSentence.eval E Empty.elim Fin.elim0 ↔ HasSingletons E := by
  simp [singletonSentence, Fml.eval, Atom.eval, HasSingletons, Fin.snoc]

@[simp] theorem eval_towerSentence {M : Type*} (E : M → M → Prop) (A : ℕ → M) (i : ℕ) :
    (towerSentence i).eval E A Fin.elim0 ↔ IsPowerSet E (A i) (A (i + 1)) := by
  simp [towerSentence, Fml.eval, Atom.eval, IsPowerSet, Fin.snoc]

@[simp] theorem eval_atConstant {M : Type*} (E : M → M → Prop) (A : ℕ → M)
    (φ : Fml Empty 1) (i : ℕ) :
    (atConstant φ i).eval E A Fin.elim0 ↔ φ.eval E Empty.elim (fun _ => A i) := by
  have hv (a : M) : Fin.snoc (Fin.elim0 : Fin 0 → M) a = (fun _ : Fin 1 => a) := by
    funext j
    fin_cases j
    rfl
  simp [atConstant, Fml.eval, Atom.eval, hv]

@[simp] theorem eval_homogeneitySentence {M : Type*} (E : M → M → Prop) (A : ℕ → M)
    (φ : Fml Empty 1) (i : ℕ) :
    (homogeneitySentence φ i).eval E A Fin.elim0 ↔
      (φ.eval E Empty.elim (fun _ => A i) ↔
       φ.eval E Empty.elim (fun _ => A (i + 1))) := by
  simp [homogeneitySentence]

/-- Any additional pure-language ambient axioms S are preserved verbatim.
The only fixed background axioms are Extensionality and singleton existence.
Thus the theorem is applicable to ZF with Foundation omitted, or to full ZF.
-/
inductive Axiom (S : Set (Fml Empty 0)) (P : Fml Empty 1 → Prop) : Fml ℕ 0 → Prop
  | ambient {φ} : φ ∈ S → Axiom S P φ.embed
  | extensionality : Axiom S P extensionalitySentence.embed
  | singletons : Axiom S P singletonSentence.embed
  | tower (i) : Axiom S P (towerSentence i)
  | homogeneity (φ) : P φ → (i : ℕ) → Axiom S P (homogeneitySentence φ i)

def theory (S : Set (Fml Empty 0)) (P : Fml Empty 1 → Prop) : Set (Fml ℕ 0) :=
  {φ | Axiom S P φ}

def StrictTheory (S : Set (Fml Empty 0)) := theory S StrictPredicative
def FullTheory (S : Set (Fml Empty 0)) := theory S Stratified

theorem strictTheory_subset_fullTheory (S : Set (Fml Empty 0)) :
    StrictTheory S ⊆ FullTheory S := by
  intro φ h
  cases h with
  | ambient h => exact .ambient h
  | extensionality => exact .extensionality
  | singletons => exact .singletons
  | tower i => exact .tower i
  | homogeneity φ h i => exact .homogeneity φ (strictPredicative_stratified h) i

end StrictHomogeneity

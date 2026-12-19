import StrictHomogeneity.BoffaSeed

namespace StrictHomogeneity
def closeAll : {n : ℕ} → Fml Empty n → Fml Empty 0
  | 0, φ => φ
  | n+1, φ => closeAll (n := n) (.all φ)

theorem eval_closeAll {M : Type} {E : M → M → Prop} {n : ℕ}
    (φ : Fml Empty n) :
    (closeAll φ).eval E Empty.elim Fin.elim0 ↔ ∀ v, φ.eval E Empty.elim v := by
  induction n with
  | zero =>
      constructor
      · intro h v
        have hv : v = Fin.elim0 := Subsingleton.elim _ _
        simpa [hv, closeAll] using h
      · intro h
        exact h _
  | succ n ih =>
      rw [closeAll, ih]
      simp only [Fml.eval]
      constructor
      · intro h v
        have hv : Fin.snoc (fun i => v i.castSucc) (v (Fin.last n)) = v := by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        rw [← hv]
        exact h _ _
      · intro h v x
        exact h _

/-- A genuine instance of the full ZF Separation scheme, parameters first. -/
def separationOpen {n : ℕ} (φ : Fml Empty (n+1)) : Fml Empty (n+1) :=
  .ex (.all (.iff'
    (.mem (.var (Fin.last (n+2))) (.var (Fin.last (n+1)).castSucc))
    (.conj (.mem (.var (Fin.last (n+2))) (.var (Fin.last n).castSucc.castSucc))
      (φ.rename (Fin.lastCases (Fin.last (n+2)) (fun i => i.castSucc.castSucc.castSucc))))))

def separationSentence {n : ℕ} (φ : Fml Empty (n+1)) : Fml Empty 0 :=
  closeAll (separationOpen φ)

theorem eval_separationOpen {M : Type} {E : M → M → Prop}
    {n : ℕ} (φ : Fml Empty (n+1)) (v : Fin n → M) (a : M) :
    (separationOpen φ).eval E Empty.elim (Fin.snoc v a) ↔
      ∃ b, ∀ x, E x b ↔ E x a ∧ φ.eval E Empty.elim (Fin.snoc v x) := by
  simp only [separationOpen, Fml.eval_ex, Fml.eval, Fml.eval_iff', Fml.eval_conj,
    Atom.eval, Fin.snoc_last, Fin.snoc_castSucc, Fml.eval_rename]
  have hv (b x : M) :
      (Fin.snoc (Fin.snoc (Fin.snoc v a) b) x) ∘
        Fin.lastCases (Fin.last (n+2)) (fun i : Fin n => i.castSucc.castSucc.castSucc) =
          Fin.snoc v x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  simp only [hv]

theorem pureSeparation_of_axioms {M : Type} {E : M → M → Prop}
    (S : Set (Fml Empty 0))
    (hsep : ∀ n (φ : Fml Empty (n+1)), separationSentence φ ∈ S)
    (hS : ∀ φ ∈ S, φ.eval E Empty.elim Fin.elim0) : PureSeparation E := by
  intro n φ a v
  have h := (eval_closeAll (E := E) (separationOpen φ)).1
    (hS _ (hsep n φ)) (Fin.snoc v a)
  exact (eval_separationOpen φ v a).1 h

def emptySentence : Fml Empty 0 := .ex (.all (.neg (.mem (.var 1) (.var 0))))

theorem eval_emptySentence {M : Type} (E : M → M → Prop) :
    emptySentence.eval E Empty.elim Fin.elim0 ↔ ∃ a, ∀ x, ¬ E x a := by
  simp [emptySentence, Fml.eval, Atom.eval, Fin.snoc]

/-- From the precise full hierarchy theory over any S containing the displayed
ZF instances to a model of full TST and ambiguity. No external permutation
or Boffa data is assumed in this theorem. -/
theorem fullTheory_to_ambiguousTower (S : Set (Fml Empty 0))
    (hsep : ∀ n (φ : Fml Empty (n+1)), separationSentence φ ∈ S)
    (hpower : powerSetSentence ∈ S) (hempty : emptySentence ∈ S)
    (h : Satisfiable (FullTheory S)) :
    ∃ (M : Type) (E : M → M → Prop), Nonempty (TypedFml.AmbiguousTower E) := by
  obtain ⟨M⟩ := h
  let E := relation M
  let A := constants M
  have hS : ∀ φ ∈ S, φ.eval E Empty.elim Fin.elim0 := by
    intro φ hφ
    simpa [E, A] using model_realizes M (Axiom.ambient (P := Stratified) hφ)
  have hA : Tower E A := fun i =>
    (eval_towerSentence E A i).1 (model_realizes M (Axiom.tower i))
  have hH : Homogeneous E A Stratified := fun φ hφ i =>
    (eval_homogeneitySentence E A φ i).1 (model_realizes M (Axiom.homogeneity φ hφ i))
  have he : Extensional E := by
    simpa [E, A] using model_realizes M (Axiom.extensionality)
  obtain ⟨e, he'⟩ := (eval_emptySentence E).1 (hS _ hempty)
  exact ⟨M, E, ⟨TypedFml.homogeneous_to_ambiguousTower A hA hH
    ((eval_powerSetSentence E).1 (hS _ hpower)) he
    (pureSeparation_of_axioms S hsep hS) e he'⟩⟩

end StrictHomogeneity

#print axioms StrictHomogeneity.fullTheory_to_ambiguousTower

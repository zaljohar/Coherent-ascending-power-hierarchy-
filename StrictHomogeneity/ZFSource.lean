import StrictHomogeneity.PureReplacement

namespace StrictHomogeneity
namespace DefinableMaps

variable {M : Type} {E : M → M → Prop}

/-- Pure formula saying that ψ(p,x,y) is globally functional. -/
def functionalOpen {k : ℕ} (ψ : Fml Empty (k+2)) : Fml Empty k :=
  .all (.ex (.conj ψ (.all (.imp
    (ψ.rename (Fin.lastCases (Fin.last (k+2)) (fun i => i.castSucc.castSucc)))
    (.equal (.var (Fin.last (k+2))) (.var (Fin.last (k+1)).castSucc))))))

/-- The pure image-set conclusion of the globally functional Replacement
instance. No external symbol occurs anywhere in this sentence. -/
def replacementConclusion {k : ℕ} (ψ : Fml Empty (k+2)) : Fml Empty k :=
  .all (.ex (.all (.iff'
    (.mem (.var (Fin.last (k+2))) (.var (Fin.last (k+1)).castSucc))
    (.ex (.conj
      (.mem (.var (Fin.last (k+3))) (.var (Fin.last k).castSucc.castSucc.castSucc))
      (ψ.rename (Fin.lastCases (Fin.last (k+2)).castSucc
        (Fin.lastCases (Fin.last (k+3)) (fun i => i.castSucc.castSucc.castSucc.castSucc)))))))))

def replacementSentence {k : ℕ} (ψ : Fml Empty (k+2)) : Fml Empty 0 :=
  closeAll (.imp (functionalOpen ψ) (replacementConclusion ψ))

theorem eval_functionalOpen {k : ℕ} (ψ : Fml Empty (k+2)) (p : Fin k → M) :
    (functionalOpen ψ).eval E Empty.elim p ↔
      ∀ x, ∃! y, ψ.eval E Empty.elim (Fin.snoc (Fin.snoc p x) y) := by
  simp only [functionalOpen, Fml.eval, Fml.eval_ex, Fml.eval_conj, Fml.eval_rename,
    Atom.eval, Fin.snoc_last, Fin.snoc_castSucc, ExistsUnique]
  have hv (x y z : M) : Fin.snoc (Fin.snoc (Fin.snoc p x) y) z ∘
      Fin.lastCases (Fin.last (k+2)) (fun i : Fin (k+1) => i.castSucc.castSucc) =
      Fin.snoc (Fin.snoc p x) z := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  simp only [hv]

theorem eval_replacementConclusion {k : ℕ} (ψ : Fml Empty (k+2)) (p : Fin k → M) :
    (replacementConclusion ψ).eval E Empty.elim p ↔
      ∀ a, ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ ψ.eval E Empty.elim (Fin.snoc (Fin.snoc p x) y) := by
  simp only [replacementConclusion, Fml.eval, Fml.eval_ex, Fml.eval_iff',
    Fml.eval_conj, Fml.eval_rename, Atom.eval, Fin.snoc_last, Fin.snoc_castSucc]
  have hv (a b y x : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc p a) b) y) x ∘
      Fin.lastCases (Fin.last (k+2)).castSucc
        (Fin.lastCases (Fin.last (k+3))
          (fun i : Fin k => i.castSucc.castSucc.castSucc.castSucc)) =
      Fin.snoc (Fin.snoc p x) y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · refine Fin.lastCases ?_ (fun l => ?_) j <;> simp
  simp only [hv]

theorem pureReplacement_of_axioms (S : Set (Fml Empty 0))
    (hrep : ∀ k (ψ : Fml Empty (k+2)), replacementSentence ψ ∈ S)
    (hS : ∀ φ ∈ S, φ.eval E Empty.elim Fin.elim0) : PureReplacement E := by
  intro k ψ p h a
  have h' := (eval_closeAll (E := E) (.imp (functionalOpen ψ) (replacementConclusion ψ))).1
    (hS _ (hrep k ψ)) p
  exact (eval_replacementConclusion ψ p).1 (h' ((eval_functionalOpen ψ p).2 h)) a

def pairingSentence : Fml Empty 0 :=
  .all (.all (.ex (.all (.iff' (.mem (.var 3) (.var 2))
    ((Fml.equal (.var 3) (.var 0)).neg.imp (.equal (.var 3) (.var 1)))))))

theorem eval_pairingSentence : pairingSentence.eval E Empty.elim Fin.elim0 ↔ HasPairs E := by
  classical
  simp [pairingSentence, HasPairs, Fml.eval, Atom.eval, Fin.snoc]
  exact forall_congr' (fun a => forall_congr' (fun b => exists_congr (fun c => forall_congr' (fun x => iff_congr Iff.rfl (by tauto)))))

/-- The ordinary Foundation axiom, using the nonempty-set formulation. -/
def foundationSentence : Fml Empty 0 :=
  .all (.imp (.ex (.mem (.var 1) (.var 0)))
    (.ex (.conj (.mem (.var 1) (.var 0))
      (.all (.imp (.mem (.var 2) (.var 1)) (Fml.mem (.var 2) (.var 0)).neg)))))

theorem eval_foundationSentence :
    foundationSentence.eval E Empty.elim Fin.elim0 ↔
      ∀ a, (∃ x, E x a) → ∃ y, E y a ∧ ∀ z, E z y → ¬ E z a := by
  simp [foundationSentence, Fml.eval, Atom.eval, Fin.snoc]

theorem no_self_of_foundation (hp : HasPairs E)
    (hf : foundationSentence.eval E Empty.elim Fin.elim0) :
    ∀ x, ¬ E x x := by
  intro x hx
  obtain ⟨y,hy,hz⟩ := (eval_foundationSentence (E := E)).1 hf (sing hp x)
    ⟨x,(sing_mem hp x x).2 rfl⟩
  have hxy := (sing_mem hp x y).1 hy
  subst y
  exact hz x hx ((sing_mem hp x x).2 rfl)

/-- The explicit fragment of standard pure ZF used by the source construction.
Any additional pure ZF axioms in S are retained, not discarded. -/
def SourceAxioms (S : Set (Fml Empty 0)) : Prop :=
  extensionalitySentence ∈ S ∧ powerSetSentence ∈ S ∧ pairingSentence ∈ S ∧
  foundationSentence ∈ S ∧
  ∀ k (ψ : Fml Empty (k+2)), replacementSentence ψ ∈ S

theorem scott_from_pure_ZF (S : Set (Fml Empty 0)) [Nonempty M]
    (hZF : SourceAxioms S)
    (hS : ∀ φ ∈ S, φ.eval E Empty.elim Fin.elim0)
    (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (lowerRank : M → M → Prop)
    (hshift : ScottShift ((eval_pairingSentence (E := E)).1 (hS _ hZF.2.2.1)) lowerRank j) :
    Satisfiable (FullTheory S) := by
  let hpair := (eval_pairingSentence (E := E)).1 (hS _ hZF.2.2.1)
  have he : Extensional E := by
    -- The fixed ambient extensionality sentence used by the hierarchy.
    simpa [extensionalitySentence, Fml.eval, Atom.eval, Fin.snoc, Extensional] using hS _ hZF.1
  exact scott_shift_to_full S hS ((eval_powerSetSentence E).1 (hS _ hZF.2.1))
    he hpair (paramReplacement_of_pure (pureReplacement_of_axioms S hZF.2.2.2.2 hS))
    (no_self_of_foundation hpair (hS _ hZF.2.2.2.1)) j hj lowerRank hshift

end DefinableMaps
end StrictHomogeneity

#print axioms StrictHomogeneity.DefinableMaps.scott_from_pure_ZF

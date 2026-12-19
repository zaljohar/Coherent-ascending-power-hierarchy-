import StrictHomogeneity.SingleFEndpoint

namespace StrictHomogeneity
open DefinableMaps CoherentTagged

namespace ExactZF

def emptyIn : Fml Empty 1 :=
  .ex ((Fml.all (Fml.mem (.var 2) (.var 1)).neg).conj (.mem (.var 1) (.var 0)))

def successor3 : Fml Empty 3 :=
  .all (.iff' (.mem (.var 3) (.var 2))
      ((Fml.mem (.var 3) (.var 1)).neg.imp (.equal (.var 3) (.var 1))))

def closedSucc : Fml Empty 1 :=
  .all (.imp (.mem (.var 1) (.var 0)) (.ex ((Fml.mem (.var 2) (.var 0)).conj successor3)))

def infinitySentence : Fml Empty 0 := .ex (emptyIn.conj closedSucc)

theorem eval_infinitySentence {M : Type} {E : M → M → Prop} :
    infinitySentence.eval E Empty.elim Fin.elim0 ↔
      ∃ a, (∃ e, (∀ x, ¬ E x e) ∧ E e a) ∧
        ∀ x, E x a → ∃ y, E y a ∧ Successor E x y := by
  classical
  simp [infinitySentence, emptyIn, closedSucc, successor3, Fml.eval, Atom.eval, Fin.snoc, Successor]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro _
  apply exists_congr
  intro y
  apply and_congr_right
  intro _
  apply forall_congr'
  intro z
  tauto

/-- Insert the domain parameter immediately before x,y. -/
def withDomain (k : ℕ) : Fin (k+2) → Fin (k+3) :=
  Fin.lastCases (Fin.last (k+2))
    (Fin.lastCases (Fin.last (k+1)).castSucc
      (fun i => i.castSucc.castSucc.castSucc))

def localFunctional {k : ℕ} (φ : Fml Empty (k+2)) : Fml Empty (k+1) :=
  .all (.imp (.mem (.var (Fin.last (k+1))) (.var (Fin.last k).castSucc))
    (.ex (.conj (φ.rename (withDomain k))
      (.all (.imp
        ((φ.rename (withDomain k)).rename
          (Fin.lastCases (Fin.last (k+3)) (fun i => i.castSucc.castSucc)))
        (.equal (.var (Fin.last (k+3))) (.var (Fin.last (k+2)).castSucc)))))))

def localConclusion {k : ℕ} (φ : Fml Empty (k+2)) : Fml Empty (k+1) :=
  .ex (.all (.iff'
    (.mem (.var (Fin.last (k+2))) (.var (Fin.last (k+1)).castSucc))
    (.ex (.conj
      (.mem (.var (Fin.last (k+3))) (.var (Fin.last k).castSucc.castSucc.castSucc))
      (φ.rename (Fin.lastCases (Fin.last (k+2)).castSucc
        (Fin.lastCases (Fin.last (k+3)) (fun i => i.castSucc.castSucc.castSucc.castSucc))))))))

def fullReplacementSentence {k : ℕ} (φ : Fml Empty (k+2)) : Fml Empty 0 :=
  closeAll (.imp (localFunctional φ) (localConclusion φ))

theorem eval_localFunctional {M : Type} {E : M → M → Prop} {k : ℕ}
    (φ : Fml Empty (k+2)) (p : Fin k → M) (a : M) :
    (localFunctional φ).eval E Empty.elim (Fin.snoc p a) ↔
    ∀ x, E x a → ∃! y, φ.eval E Empty.elim (Fin.snoc (Fin.snoc p x) y) := by
  simp only [localFunctional,Fml.eval,Fml.eval_ex,Fml.eval_conj,Fml.eval_rename,
    Atom.eval,Fin.snoc_last,Fin.snoc_castSucc,ExistsUnique]
  have h₁ (x y : M) : Fin.snoc (Fin.snoc (Fin.snoc p a) x) y ∘ withDomain k =
      Fin.snoc (Fin.snoc p x) y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [withDomain]
    · refine Fin.lastCases ?_ (fun l => ?_) j <;> simp [withDomain]
  have h₂ (x y z : M) : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc p a) x) y) z ∘
      Fin.lastCases (Fin.last (k+3)) (fun i : Fin (k+2) => i.castSucc.castSucc)) =
      Fin.snoc (Fin.snoc (Fin.snoc p a) x) z := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  simp only [h₁,h₂]

theorem eval_localConclusion {M : Type} {E : M → M → Prop} {k : ℕ}
    (φ : Fml Empty (k+2)) (p : Fin k → M) (a : M) :
    (localConclusion φ).eval E Empty.elim (Fin.snoc p a) ↔
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ φ.eval E Empty.elim (Fin.snoc (Fin.snoc p x) y) := by
  simp only [localConclusion,Fml.eval,Fml.eval_ex,Fml.eval_iff',Fml.eval_conj,
    Fml.eval_rename,Atom.eval,Fin.snoc_last,Fin.snoc_castSucc]
  have hv (b y x : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc p a) b) y) x ∘
      Fin.lastCases (Fin.last (k+2)).castSucc
        (Fin.lastCases (Fin.last (k+3))
          (fun i : Fin k => i.castSucc.castSucc.castSucc.castSucc)) =
      Fin.snoc (Fin.snoc p x) y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · refine Fin.lastCases ?_ (fun l => ?_) j <;> simp
  simp only [hv]

theorem full_implies_global {M : Type} {E : M → M → Prop} {k : ℕ}
    (φ : Fml Empty (k+2))
    (h : (fullReplacementSentence φ).eval E Empty.elim Fin.elim0) :
    (replacementSentence φ).eval E Empty.elim Fin.elim0 := by
  apply (eval_closeAll (.imp (functionalOpen φ) (replacementConclusion φ))).2
  intro p hp
  apply (eval_replacementConclusion φ p).2
  intro a
  have h' := (eval_closeAll (.imp (localFunctional φ) (localConclusion φ))).1 h
    (Fin.snoc p a)
  exact (eval_localConclusion φ p a).1 (h' ((eval_localFunctional φ p a).2
    (fun x _ => (eval_functionalOpen φ p).1 hp x)))

/-- The exact nine pure ZF axiom groups, with local-domain Replacement. -/
inductive Axiom : Fml Empty 0 → Prop where
  | ext : Axiom extensionalitySentence
  | empty : Axiom emptySentence
  | pair : Axiom pairingSentence
  | union : Axiom unionSentence
  | power : Axiom powerSetSentence
  | infinity : Axiom infinitySentence
  | foundation : Axiom foundationSentence
  | separation (n : ℕ) (φ : Fml Empty (n+1)) : Axiom (separationSentence φ)
  | replacement (n : ℕ) (φ : Fml Empty (n+2)) : Axiom (fullReplacementSentence φ)

def ZF : Set (Fml Empty 0) := {φ | Axiom φ}

/-- Add ONLY the logically entailed globally-functional instances needed by the
existing construction. This is a conservative enlargement of the pure theory. -/
def ZFplus : Set (Fml Empty 0) := ZF ∪ {φ | ∃ (k : ℕ) (ψ : Fml Empty (k+2)), φ = replacementSentence ψ}

theorem ZF_subset : ZF ⊆ ZFplus := Set.subset_union_left
theorem plus_source : SourceAxioms ZFplus :=
  ⟨Or.inl .ext,Or.inl .power,Or.inl .pair,Or.inl .foundation,
    fun k ψ => Or.inr ⟨k,ψ,rfl⟩⟩
theorem plus_union : unionSentence ∈ ZFplus := Or.inl .union
theorem plus_empty : emptySentence ∈ ZFplus := Or.inl .empty
theorem plus_sep (n : ℕ) (φ : Fml Empty (n+1)) : separationSentence φ ∈ ZFplus :=
  Or.inl (.separation n φ)

theorem exact_to_plus {M : Type} {E : M → M → Prop}
    (h : ∀ φ ∈ ZF, φ.eval E Empty.elim Fin.elim0) :
    ∀ φ ∈ ZFplus, φ.eval E Empty.elim Fin.elim0 := by
  intro φ hφ
  rcases hφ with hφ | ⟨k,ψ,rfl⟩
  · exact h φ hφ
  · exact full_implies_global ψ (h _ (.replacement k ψ))

theorem boffa_to_plus (cmp : Fml Empty 2) (h : BoffaSatisfiableWithRank ZF cmp) :
    BoffaSatisfiableWithRank ZFplus cmp := by
  obtain ⟨M,hne,E,hS,rest⟩ := h
  exact ⟨M,hne,E,exact_to_plus hS,rest⟩

end ExactZF
end StrictHomogeneity

#print axioms StrictHomogeneity.ExactZF.full_implies_global

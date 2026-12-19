import StrictHomogeneity.TaggedPredication

namespace StrictHomogeneity
namespace CoherentTagged
open DefinableMaps
variable {M : Type} {E : M → M → Prop}

/-- The actual target presentation, with ONLY one external function symbol F.
No family of maps, no internal graphs, no homogeneity hypothesis. -/
structure SingleF (E : M → M → Prop) where
  hp : HasPairs E
  P : ℕ → M
  level : ℕ → M
  B : ℕ → M
  F : M → M
  power : ∀ i, IsPowerSet E (P i) (P (i+1))
  successor : ∀ i, Successor E (level (i+1)) (level i)
  distinct : Function.Injective level
  tagged : ∀ i z, E z (B i) ↔ ∃ p, E p (P i) ∧ z = ordered hp p (level i)
  range : ∀ i x, E x (B i) → E (F x) (B (i+1))
  injective : ∀ i x y, E x (B i) → E y (B i) → F x = F y → x = y
  surjective : ∀ i y, E y (B (i+1)) → ∃ x, E x (B i) ∧ F x = y
  coherent : ∀ i x y, E x (B (i+1)) → E y (B i) →
    ((∃ p q l k, x = ordered hp q l ∧ y = ordered hp p k ∧ Successor E l k ∧ E q p) ↔
      (∃ p q l k, F x = ordered hp q l ∧ F y = ordered hp p k ∧ Successor E l k ∧ E q p))

namespace SingleF
variable (H : SingleF E)
def TaggedMem (x y : M) : Prop :=
  ∃ p q l k, x = ordered H.hp q l ∧ y = ordered H.hp p k ∧ Successor E l k ∧ E q p
def Carrier := {x // E x (H.B 0)}
def collapsed (x y : H.Carrier) : Prop := H.TaggedMem (H.F x.val) y.val

theorem tiers_disjoint (i j : ℕ) (hij : i ≠ j) (x : M) :
    E x (H.B i) → ¬ E x (H.B j) := by
  intro hi hj
  obtain ⟨p,hp,hp'⟩ := (H.tagged i x).1 hi
  obtain ⟨q,hq,hq'⟩ := (H.tagged j x).1 hj
  have h := ordered_injective H.hp (a₁ := (p,H.level i)) (a₂ := (q,H.level j))
    (hp'.symm.trans hq')
  exact hij (H.distinct (congrArg Prod.snd h))
end SingleF

def Hierarchy.toSingleF (H : Hierarchy E) : SingleF E :=
  ⟨H.hp,H.P,H.level,H.B,H.F,H.power,H.successor,H.distinct,H.tagged,
    H.F_range,H.F_inj,H.F_surj,H.F_coherent⟩

def SingleFSatisfiable (S : Set (Fml Empty 0)) : Prop :=
  ∃ (M : Type) (_ : Nonempty M) (E : M → M → Prop),
    (∀ φ ∈ S, φ.eval E Empty.elim Fin.elim0) ∧ Nonempty (SingleF E)

theorem con_boffa_to_con_singleF (S : Set (Fml Empty 0)) (cmp : Fml Empty 2)
    (hZF : SourceAxioms S) (hU : unionSentence ∈ S) (h0 : emptySentence ∈ S)
    (h : BoffaSatisfiableWithRank S cmp) : SingleFSatisfiable S := by
  obtain ⟨M,hne,E,hS,⟨H⟩⟩ := boffa_to_coherent_tagged S cmp hZF hU h0 h
  exact ⟨M,hne,E,hS,⟨H.toSingleF⟩⟩

/-- Full NF comprehension in the exact pure membership syntax. -/
structure NFModel {D : Type} (R : D → D → Prop) : Prop where
  nonempty : Nonempty D
  extensionality : Extensional R
  comprehension : ∀ n (φ : Fml Empty (n+1)), (∃ ρ, Typed none φ ρ) →
    ∀ w : Fin n → D, ∃ a, ∀ x, R x a ↔ φ.eval R Empty.elim (Fin.snoc w x)

theorem Hierarchy.taggedNF [Nonempty M] (H : Hierarchy E)
    (he : Extensional E) (sep : PureSeparation E) : NFModel H.toSingleF.collapsed := by
  have hne : Nonempty (H.Carrier 0) :=
    ⟨H.tag 0 ⟨H.P 1,(H.power 0 _).2 (fun x hx => hx)⟩⟩
  exact ⟨hne,H.tagged_extensionality he,H.tagged_comprehension sep⟩

/-- The entire relative model existence result, with the single-F tagged
hierarchy AND the full NF model on its actual original internal tagged set. -/
theorem con_boffa_to_singleF_and_NF (S : Set (Fml Empty 0)) (cmp : Fml Empty 2)
    (hZF : SourceAxioms S) (hU : unionSentence ∈ S) (h0 : emptySentence ∈ S)
    (hsep : ∀ n (φ : Fml Empty (n+1)), separationSentence φ ∈ S)
    (h : BoffaSatisfiableWithRank S cmp) :
    ∃ (M : Type) (_ : Nonempty M) (E : M → M → Prop),
      (∀ φ ∈ S, φ.eval E Empty.elim Fin.elim0) ∧
      ∃ H : SingleF E, NFModel H.collapsed := by
  obtain ⟨M,hne,E,hS,⟨H⟩⟩ := boffa_to_coherent_tagged S cmp hZF hU h0 h
  letI := hne
  have he : Extensional E := by
    simpa [extensionalitySentence,Fml.eval,Atom.eval,Fin.snoc,Extensional] using hS _ hZF.1
  exact ⟨M,hne,E,hS,H.toSingleF,H.taggedNF he (pureSeparation_of_axioms S hsep hS)⟩

end CoherentTagged
end StrictHomogeneity

#print axioms StrictHomogeneity.CoherentTagged.con_boffa_to_con_singleF
#print axioms StrictHomogeneity.CoherentTagged.con_boffa_to_singleF_and_NF

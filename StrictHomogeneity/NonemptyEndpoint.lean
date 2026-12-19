import StrictHomogeneity.NonemptyBridge

namespace StrictHomogeneity
namespace Untagged
open FirstOrder Language DefinableMaps
variable {M : Type} {E : M → M → Prop}

/-- Nonempty powers are obtained by deleting exactly the ambient empty set. -/
theorem positivePower_delete (he : Extensional E) {c d e zero : M}
    (hd : IsPowerSet E d c) (hp : PositivePower E e c) (hz : ∀ x, ¬ E x zero) :
    ∀ x, E x e ↔ E x d ∧ x ≠ zero := by
  classical
  intro x
  rw [hp,hd]
  have h : InhabitedSet E x ↔ x ≠ zero := by
    constructor
    · rintro ⟨y,hy⟩ rfl
      exact hz y hy
    · intro h
      by_contra hn
      apply h
      apply he
      intro y
      exact iff_of_false (fun hy => hn ⟨y,hy⟩) (hz y)
  rw [h,and_comm]

/-- A local semantic obligation which suffices to delete the empty subset
from the double powerset of a Boffa witness. It does not mention an
inverted tower, predication, or NF. -/
def DeletionObligation (cmp : Fml Empty 2) : Prop :=
  ∀ (M : Type) [Nonempty M] (E : M → M → Prop),
    (∀ φ ∈ ExactZF.ZF, φ.eval E Empty.elim Fin.elim0) →
    ∀ (hp : HasPairs E) (j : M ≃ M),
      (∀ x y, E (j x) (j y) ↔ E x y) →
      ScottShift hp (fun x y => cmp.eval E Empty.elim ![x,y]) j →
      DoublePowerDeletion E j hp (fun x y => cmp.eval E Empty.elim ![x,y])

/-- VERIFIED conditional endpoint from the literal previous Boffa-ZF
theory. The remaining finite-cardinal/infinitude lemma is an explicit
argument, not an admitted theorem. -/
theorem boffaZF_to_NF0_given_deletion (cmp : Fml Empty 2)
    (h : (ExactFO.Source.BoffaZF cmp).IsSatisfiable)
    (hdel : DeletionObligation cmp) :
    NontrivialTheory.IsSatisfiable ∧
      ∃ (M : Type) (_ : Nonempty M) (E : M → M → Prop),
        (∀ φ ∈ ExactZF.ZF, φ.eval E Empty.elim Fin.elim0) ∧
        ∃ H : Hierarchy E, NF0Model H.collapsed := by
  obtain ⟨M,hne,E,hZF,hp,j,hj,hshift⟩ := ExactFO.Source.model_to_semantics cmp h
  letI := hne
  exact relative_with_deletion cmp ⟨M,hne,E,hZF,hp,j,hj,hshift,hdel M E hZF hp j hj hshift⟩

/-- The exact requested theory (without the extra nontriviality axiom)
is a subtheory of the theory modeled above. -/
theorem nontrivial_to_original (h : NontrivialTheory.IsSatisfiable) :
    (StrictHomogeneity.Untagged.Theory).IsSatisfiable := by
  exact h.mono Set.subset_union_left

end Untagged
end StrictHomogeneity

#print axioms StrictHomogeneity.Untagged.boffaZF_to_NF0_given_deletion
#print axioms StrictHomogeneity.Untagged.positivePower_delete
#print axioms StrictHomogeneity.Untagged.delete_by_subshift

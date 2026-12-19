import StrictHomogeneity.BoffaFinite

namespace StrictHomogeneity

/-- Intermediate semantic data, not a replacement definition of Boffa-ZF. -/
structure BoffaPermutationData {M : Type} (E : M → M → Prop) where
  j : M ≃ M
  j_mem : ∀ x y, E (j x) (j y) ↔ E x y
  p : ℕ → M ≃ M
  p_mem : ∀ k x y, E (p k x) (p (k+1) y) ↔ E x y
  B : ℕ → M
  power : ∀ k, IsPowerSet E (B (k+1)) (B k)
  seed : ∀ x, E x (j (B 0)) ↔ E (p 0 x) (B 1)

def BoffaPermutationData.chain {M : Type} {E : M → M → Prop}
    (D : BoffaPermutationData E) : ShiftChain E where
  f n := D.j.trans (D.p n)
  mem k x y := ((D.p_mem k (D.j x) (D.j y)).trans (D.j_mem x y)).symm

theorem BoffaPermutationData.shift {M : Type} {E : M → M → Prop}
    (D : BoffaPermutationData E) (he : Extensional E) (n : ℕ) :
    D.chain.f (n+1) (D.B n) = D.B (n+1) := by
  induction n with
  | zero =>
      apply he
      intro z
      obtain ⟨x, rfl⟩ := (D.chain.f 0).surjective z
      rw [← D.chain.mem]
      exact (D.j_mem x (D.B 0)).symm.trans (D.seed (D.j x))
  | succ n ih =>
      apply he
      intro z
      obtain ⟨x, rfl⟩ := (D.chain.f (n+1)).surjective z
      rw [← D.chain.mem, D.power n, D.power (n+1)]
      constructor
      · intro h w hw
        obtain ⟨v, rfl⟩ := (D.chain.f n).surjective w
        rw [← D.chain.mem] at hw
        rw [← ih, ← D.chain.mem]
        exact h v hw
      · intro h v hv
        have hh := h (D.chain.f n v) ((D.chain.mem n v x).1 hv)
        rw [← ih, ← D.chain.mem] at hh
        exact hh

def BoffaPermutationData.toShiftedPowers {M : Type} {E : M → M → Prop}
    (D : BoffaPermutationData E) (he : Extensional E) : ShiftedPowers E where
  toShiftChain := D.chain
  B := D.B
  power := D.power
  shift := D.shift he

theorem permutationData_satisfiable_full (S : Set (Fml Empty 0))
    {M : Type} [Nonempty M] {E : M → M → Prop}
    (hS : ∀ φ ∈ S, φ.eval E Empty.elim Fin.elim0)
    (he : Extensional E) (hs : HasSingletons E)
    (D : BoffaPermutationData E) : Satisfiable (FullTheory S) :=
  shiftedPowers_satisfiable S hS he hs (D.toShiftedPowers he)

end StrictHomogeneity

#print axioms StrictHomogeneity.permutationData_satisfiable_full

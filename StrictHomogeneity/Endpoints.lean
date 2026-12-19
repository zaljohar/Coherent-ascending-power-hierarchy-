import StrictHomogeneity.SeparationBridge

namespace StrictHomogeneity

theorem seed_to_full_hierarchy (S : Set (Fml Empty 0))
    {M : Type} [Nonempty M] {E : M → M → Prop}
    (hS : ∀ φ ∈ S, φ.eval E Empty.elim Fin.elim0)
    (hp : HasPowerSets E) (he : Extensional E) (hs : HasSingletons E)
    (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (b c : M) (hc : IsPowerSet E c b)
    (h : {x // E x (j b)} ≃ {x // E x c})
    (hd : ∀ x, E x (j b) → ¬ E x c)
    (L : LiftSystem E) (hL : L.admitted (exchangeEquiv h hd)) :
    Satisfiable (FullTheory S) :=
  permutationData_satisfiable_full S hS he hs
    (data_from_seed j hj hp he b c hc h hd L hL)

end StrictHomogeneity

#print axioms StrictHomogeneity.seed_to_full_hierarchy

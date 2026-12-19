import StrictHomogeneity.TowerConsistency

namespace StrictHomogeneity

open FirstOrder Language

/-- A chain of external permutations with adjacent membership preservation. -/
structure ShiftChain {M : Type} (E : M → M → Prop) where
  f : ℕ → M ≃ M
  mem : ∀ k x y, E x y ↔ E (f k x) (f (k+1) y)

/-- All stratified formulae are preserved by a sufficiently high application
of a chain of adjacent membership-preserving permutations. -/
theorem ShiftChain.eventual_eval {M : Type} {E : M → M → Prop}
    (F : ShiftChain E) {n : ℕ} {φ : Fml Empty n} {ρ : Fin n → ℤ}
    (h : Typed none φ ρ) :
    ∃ K : ℤ, ∀ d : ℤ, K ≤ d → ∀ v : Fin n → M,
      φ.eval E Empty.elim v ↔
      φ.eval E Empty.elim (fun i => F.f ((ρ i + d).toNat) (v i)) := by
  induction φ with
  | bot => exact ⟨0, fun _ _ _ => Iff.rfl⟩
  | equal a b =>
      cases a with
      | constant c => exact c.elim
      | var i =>
        cases b with
        | constant c => exact c.elim
        | var j =>
          have hij : ρ i = ρ j := h
          exact ⟨0, fun _ _ _ => by simp [Fml.eval, Atom.eval, hij]⟩
  | mem a b =>
      cases a with
      | constant c => exact c.elim
      | var i =>
        cases b with
        | constant c => exact c.elim
        | var j =>
          have hij : ρ j = ρ i + 1 := h
          refine ⟨-ρ i, fun d hd v => ?_⟩
          have hnat : (ρ j + d).toNat = (ρ i + d).toNat + 1 := by omega
          simpa only [Fml.eval, Atom.eval, hnat] using
            F.mem (ρ i + d).toNat (v i) (v j)
  | imp φ ψ ihφ ihψ =>
      obtain ⟨K, hK⟩ := ihφ h.1
      obtain ⟨L, hL⟩ := ihψ h.2
      exact ⟨max K L, fun d hd v => by
        simp only [Fml.eval, hK d (by omega : K ≤ d) v,
          hL d (by omega : L ≤ d) v]⟩
  | all φ ih =>
      obtain ⟨t, _, ht⟩ := h
      obtain ⟨K, hK⟩ := ih ht
      refine ⟨K, fun d hd v => ?_⟩
      have hv (a : M) :
        (fun i : Fin (_ + 1) => F.f ((Fin.snoc (α := fun _ => ℤ) ρ t i + d).toNat) (Fin.snoc (α := fun _ => M) v a i)) =
          Fin.snoc (fun i => F.f ((ρ i + d).toNat) (v i))
            (F.f ((t+d).toNat) a) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      simp only [Fml.eval]
      constructor
      · intro H b
        obtain ⟨a, rfl⟩ := (F.f ((t+d).toNat)).surjective b
        simpa only [hv] using (hK d hd (Fin.snoc v a)).1 (H a)
      · intro H a
        apply (hK d hd (Fin.snoc v a)).2
        rw [hv]
        exact H _

/-- A chain carrying successive powerset iterates to their successors. -/
structure ShiftedPowers {M : Type} (E : M → M → Prop) extends ShiftChain E where
  B : ℕ → M
  power : ∀ k, IsPowerSet E (B (k+1)) (B k)
  shift : ∀ k, f (k+1) (B k) = B (k+1)

theorem ShiftedPowers.eventual_homogeneity {M : Type} {E : M → M → Prop}
    (F : ShiftedPowers E) {φ : Fml Empty 1} (h : Stratified φ) :
    ∃ K : ℕ, ∀ k ≥ K, φ.eval E Empty.elim (fun _ => F.B k) ↔
        φ.eval E Empty.elim (fun _ => F.B (k+1)) := by
  obtain ⟨L, hL⟩ := F.toShiftChain.eventual_eval (stratified_normalized h)
  refine ⟨L.toNat, fun k hk => ?_⟩
  have hd : L ≤ (k : ℤ) + 1 := by omega
  simpa [F.shift] using hL ((k : ℤ)+1) hd (fun _ => F.B k)

theorem shiftedPowers_satisfiable (S : Set (Fml Empty 0))
    {M : Type} [Nonempty M] {E : M → M → Prop}
    (hS : ∀ φ ∈ S, φ.eval E Empty.elim Fin.elim0)
    (he : Extensional E) (hs : HasSingletons E)
    (F : ShiftedPowers E) : Satisfiable (FullTheory S) := by
  apply Theory.isSatisfiable_iff_isFinitelySatisfiable.2
  intro Δ hΔ
  have hb : ∀ σ ∈ Δ, ∃ K : ℕ, ∀ N ≥ K,
      ∃ φ : Fml ℕ 0, φ.toFO = σ ∧
        φ.eval E (fun i => F.B (N-i)) Fin.elim0 := by
    intro σ hσ
    obtain ⟨φ, hφ, rfl⟩ := hΔ hσ
    cases hφ with
    | ambient h =>
        exact ⟨0, fun N _ => ⟨_, rfl, by simpa using hS _ h⟩⟩
    | extensionality =>
        exact ⟨0, fun N _ => ⟨_, rfl, by simpa using he⟩⟩
    | singletons =>
        exact ⟨0, fun N _ => ⟨_, rfl, by simpa using hs⟩⟩
    | tower i =>
        refine ⟨i+1, fun N hN => ⟨_, rfl, ?_⟩⟩
        apply (eval_towerSentence _ _ _).2
        have h : N-(i+1)+1 = N-i := by omega
        simpa only [h] using F.power (N-(i+1))
    | homogeneity φ hp i =>
        obtain ⟨K, hK⟩ := F.eventual_homogeneity hp
        refine ⟨K+i+1, fun N hN => ⟨_, rfl, ?_⟩⟩
        apply (eval_homogeneitySentence _ _ _ _).2
        have h : N-(i+1)+1 = N-i := by omega
        simpa only [h] using (hK (N-(i+1)) (by omega)).symm
  obtain ⟨N, hN⟩ := finite_uniform_bound Δ _ hb
  letI := structureOn E (fun i => F.B (N-i))
  haveI : M ⊨ (Δ : language.Theory) := ⟨by
    intro σ hσ
    obtain ⟨φ, rfl, hφ⟩ := hN N le_rfl σ hσ
    exact (Fml.realize_sentence_toFO φ).2 hφ⟩
  exact Theory.Model.isSatisfiable M

end StrictHomogeneity

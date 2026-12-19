import StrictHomogeneity.Equivalence

/-!
Relative consistency of the BARE external powerset tower. No homogeneity
assumption occurs in this file's consistency theorem. The ambient theory S
is arbitrary, and every one of its axioms is retained. The sole requirement
on S is that it include the explicitly encoded Power Set axiom. This gives
the requested application to ZFC, as well as to ZF.
-/

namespace StrictHomogeneity

open FirstOrder Language

def HasPowerSets {M : Type*} (E : M → M → Prop) : Prop :=
  ∀ b, ∃ a, IsPowerSet E a b

/-- ∀b ∃a ∀z (z ∈ a ↔ ∀u (u ∈ z → u ∈ b)). -/
def powerSetSentence : Fml Empty 0 :=
  .all (Fml.ex (.all (Fml.iff'
    (.mem (.var 2) (.var 1))
    (.all (.imp (.mem (.var 3) (.var 2)) (.mem (.var 3) (.var 0)))))))

@[simp] theorem eval_powerSetSentence {M : Type*} (E : M → M → Prop) :
    powerSetSentence.eval E Empty.elim Fin.elim0 ↔ HasPowerSets E := by
  simp [powerSetSentence, Fml.eval, Atom.eval, HasPowerSets, IsPowerSet, Fin.snoc]

/-- Expand the language by the constants, adding NO new axioms yet. -/
def AmbientTheory (S : Set (Fml Empty 0)) : Set (Fml ℕ 0) := Fml.embed '' S

/-- Model existence for S in its ORIGINAL pure language, before any constants
are introduced. There is no tower, or named tower object, in this premise. -/
def PureSatisfiable (S : Set (Fml Empty 0)) : Prop :=
  ∃ (M : Type) (_ : Nonempty M) (E : M → M → Prop),
    ∀ φ ∈ S, φ.eval E Empty.elim Fin.elim0

/-- Adding unused primitive constants preserves model existence. -/
theorem pure_satisfiable_iff_ambient (S : Set (Fml Empty 0)) :
    PureSatisfiable S ↔ Satisfiable (AmbientTheory S) := by
  constructor
  · rintro ⟨M, hM, E, hS⟩
    letI := hM
    obtain ⟨seed⟩ := hM
    apply model_satisfiable E (fun _ => seed)
    rintro _ ⟨φ, hφ, rfl⟩
    simpa using hS φ hφ
  · rintro ⟨M⟩
    refine ⟨M, inferInstance, relation M, fun φ hφ => ?_⟩
    have hφ' := model_realizes M (show φ.embed ∈ AmbientTheory S from ⟨φ, hφ, rfl⟩)
    simpa using hφ'

inductive TowerOnlyAxiom (S : Set (Fml Empty 0)) : Fml ℕ 0 → Prop
  | ambient {φ} : φ ∈ S → TowerOnlyAxiom S φ.embed
  | tower (i : ℕ) : TowerOnlyAxiom S (towerSentence i)

/-- The ambient theory S plus Tower, WITHOUT any homogeneity schema. -/
def TowerOnlyTheory (S : Set (Fml Empty 0)) : Set (Fml ℕ 0) :=
  {φ | TowerOnlyAxiom S φ}

def PartialTower {M : Type*} (E : M → M → Prop) (A : ℕ → M) (N : ℕ) : Prop :=
  ∀ i, i < N → IsPowerSet E (A i) (A (i + 1))

/-- A finite list of powerset iterates exists by finite induction. No global
choice of a powerset operation and no internally infinite tower is needed. -/
theorem finite_powerset_iterates {M : Type*} {E : M → M → Prop}
    (hp : HasPowerSets E) (seed : M) (N : ℕ) :
    ∃ f : ℕ → M, ∀ j, j < N → IsPowerSet E (f (j + 1)) (f j) := by
  classical
  induction N with
  | zero => exact ⟨fun _ => seed, by simp⟩
  | succ N ih =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨p, hp⟩ := hp (f N)
      refine ⟨Function.update f (N + 1) p, fun j hj => ?_⟩
      by_cases h : j = N
      · subst j
        simpa [Function.update] using hp
      · have hj' : j < N := by omega
        have h₀ : j ≠ N + 1 := by omega
        simpa [Function.update, h, h₀] using hf j hj'

/-- Reverse a finite powerset iteration to realize A_i = P(A_(i+1))
for all i < N, in exactly the ORIGINAL ambient membership structure. -/
theorem finite_tower_expansion {M : Type*} {E : M → M → Prop}
    (hp : HasPowerSets E) (seed : M) (N : ℕ) :
    ∃ A : ℕ → M, PartialTower E A N := by
  obtain ⟨f, hf⟩ := finite_powerset_iterates hp seed N
  refine ⟨fun i => f (N - i), fun i hi => ?_⟩
  have h₀ : N - (i + 1) < N := by omega
  have h₁ : N - (i + 1) + 1 = N - i := by omega
  simpa only [h₁] using hf (N - (i + 1)) h₀

/-- A single axiom of S + Tower is true in every long enough finite tower
expansion of a model of S. Ambient axioms have threshold zero. -/
theorem tower_axiom_threshold {M : Type*} {E : M → M → Prop}
    {S : Set (Fml Empty 0)}
    (hS : ∀ φ ∈ S, φ.eval E Empty.elim Fin.elim0)
    {σ : Fml ℕ 0} (hσ : σ ∈ TowerOnlyTheory S) :
    ∃ K : ℕ, ∀ N, K ≤ N → ∀ A : ℕ → M,
      PartialTower E A N → σ.eval E A Fin.elim0 := by
  cases hσ with
  | ambient hφ =>
      refine ⟨0, fun _ _ A _ => ?_⟩
      simpa using hS _ hφ
  | tower i =>
      refine ⟨i + 1, fun N hN A hA => ?_⟩
      exact (eval_towerSentence E A i).2 (hA i (by omega))

/-- CON(S) ⇒ CON(S + Tower), in the model-existence formulation, for ANY
pure first-order theory S containing the Power Set axiom. In particular S
may be ZFC, retaining both Choice and Foundation. Compactness is proved in
mathlib and is invoked here, rather than assumed as an extra hypothesis. -/
theorem tower_relative_consistency_expanded (S : Set (Fml Empty 0))
    (hPower : powerSetSentence ∈ S) (h : Satisfiable (AmbientTheory S)) :
    Satisfiable (TowerOnlyTheory S) := by
  obtain ⟨M⟩ := h
  let E : M → M → Prop := relation M
  have hS : ∀ φ ∈ S, φ.eval E Empty.elim Fin.elim0 := by
    intro φ hφ
    have hφ' := model_realizes M (show φ.embed ∈ AmbientTheory S from ⟨φ, hφ, rfl⟩)
    simpa using hφ'
  have hp : HasPowerSets E := (eval_powerSetSentence E).1 (hS _ hPower)
  obtain ⟨seed⟩ := (inferInstance : Nonempty M)
  apply Theory.isSatisfiable_iff_isFinitelySatisfiable.2
  intro Δ hΔ
  have hbounds : ∀ σ ∈ Δ, ∃ K : ℕ, ∀ N, K ≤ N →
      ∀ A : ℕ → M, PartialTower E A N →
      ∃ φ : Fml ℕ 0, φ.toFO = σ ∧ φ.eval E A Fin.elim0 := by
    intro σ hσ
    obtain ⟨φ, hφ, rfl⟩ := hΔ hσ
    obtain ⟨K, hK⟩ := tower_axiom_threshold hS hφ
    exact ⟨K, fun N hN A hA => ⟨φ, rfl, hK N hN A hA⟩⟩
  obtain ⟨N, hN⟩ := finite_uniform_bound Δ _ hbounds
  obtain ⟨A, hA⟩ := finite_tower_expansion hp seed N
  letI := structureOn E A
  haveI : M ⊨ (Δ : language.Theory) := ⟨by
    intro σ hσ
    obtain ⟨φ, rfl, hφ⟩ := hN N le_rfl σ hσ A hA
    exact (Fml.realize_sentence_toFO φ).2 hφ⟩
  exact Theory.Model.isSatisfiable M

/-- The requested relative consistency statement starts with a model of the
PURE ambient theory S. Neither Tower nor Homogeneity is assumed. -/
theorem tower_relative_consistency (S : Set (Fml Empty 0))
    (hPower : powerSetSentence ∈ S) (h : PureSatisfiable S) :
    Satisfiable (TowerOnlyTheory S) :=
  tower_relative_consistency_expanded S hPower ((pure_satisfiable_iff_ambient S).1 h)

/-- The reverse direction is just passage to a subtheory. -/
theorem tower_satisfiable_implies_ambient (S : Set (Fml Empty 0))
    (h : Satisfiable (TowerOnlyTheory S)) : Satisfiable (AmbientTheory S) := by
  apply h.mono
  rintro _ ⟨φ, ⟨ψ, hψ, rfl⟩, rfl⟩
  exact ⟨ψ.embed, TowerOnlyAxiom.ambient hψ, rfl⟩

/-- Equiconsistency/equisatisfiability of S and S + Tower. -/
theorem tower_equisatisfiable (S : Set (Fml Empty 0)) (hPower : powerSetSentence ∈ S) :
    PureSatisfiable S ↔ Satisfiable (TowerOnlyTheory S) :=
  ⟨tower_relative_consistency S hPower,
    fun h => (pure_satisfiable_iff_ambient S).2 (tower_satisfiable_implies_ambient S h)⟩

end StrictHomogeneity

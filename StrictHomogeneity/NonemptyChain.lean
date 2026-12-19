import StrictHomogeneity.NonemptySeed

namespace StrictHomogeneity
namespace Untagged
open DefinableMaps
variable {M : Type} {E : M → M → Prop}

structure PositiveChain (E : M → M → Prop) extends ShiftChain E where
  B : ℕ → M
  power : ∀ k, PositivePower E (B (k+1)) (B k)
  shift : ∀ k, f (k+1) (B k) = B (k+1)
  disjoint : ∀ i j, i ≠ j → ∀ x, E x (B i) → ¬ E x (B j)
  inhabited : ∀ i, InhabitedSet E (B i)

theorem disjoint_chain {B : ℕ → M} {zero : M} (hz : ∀ x, ¬ E x zero)
    (base : ∀ x, E x (B 0) → E zero x)
    (power : ∀ i, PositivePower E (B (i+1)) (B i)) :
    ∀ i j, i ≠ j → ∀ x, E x (B i) → ¬ E x (B j) := by
  have hzB (i : ℕ) : ¬ E zero (B i) := by
    cases i with
    | zero => exact fun h => hz zero (base _ h)
    | succ i => exact fun h => (hz _) (((power i _).1 h).1.choose_spec)
  have baseD (j : ℕ) (x : M) (hx : E x (B 0)) : ¬ E x (B (j+1)) :=
    fun h => hzB j (((power j _).1 h).2 _ (base _ hx))
  intro i
  induction i with
  | zero =>
    intro j hj x hx
    cases j with
    | zero => contradiction
    | succ j => exact baseD j x hx
  | succ i ih =>
    intro j hj x hx hy
    cases j with
    | zero => exact baseD i x hy hx
    | succ j =>
      obtain ⟨z,hz'⟩ := ((power i _).1 hx).1
      exact ih j (by omega) z (((power i _).1 hx).2 _ hz') (((power j _).1 hy).2 _ hz')

/-- Pure source datum: an internal bijection from j(a) to the nonempty
powerset of a, where a itself is inhabited. -/
def PositiveSeed (E : M → M → Prop) (j : M ≃ M) : Prop :=
  ∃ a c, InhabitedSet E a ∧ PositivePower E c a ∧ Nonempty (InternalBijection E (j a) c)

theorem build_chain [Nonempty M] (he : Extensional E) (hp : HasPairs E)
    (hpow : HasPowerSets E) (hs : PureSeparation E) (hr : ParamReplacement E)
    {zero : M} (hz : ∀ x, ¬ E x zero)
    (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (hseed : PositiveSeed E j) : Nonempty (PositiveChain E) := by
  obtain ⟨a,c,ha,hc,⟨h⟩⟩ := hseed
  obtain ⟨b,⟨r⟩,hb⟩ := recoding hp he hr hz a
  obtain ⟨d,hd⟩ := positivePower_exists hpow hs b
  let g := positiveBijection he hr (code_def hp he zero) (code_injective hp hz) hb hc hd
  let h' := (r.auto j hj).symm.trans (h.trans g)
  have hzj : j zero = zero := by
    apply he
    intro x
    obtain ⟨y,rfl⟩ := j.surjective x
    rw [hj]
    exact iff_of_false (hz y) (hz (j y))
  have base (x : M) (hx : E x b) : E zero x := by
    obtain ⟨y,hy,rfl⟩ := (hb _).1 hx
    exact (pair_mem hp _ _ _).2 (Or.inl rfl)
  have hzB : ¬ E zero b := fun h => hz zero (base _ h)
  have disj (x : M) (hx : E x (j b)) : ¬ E x d := by
    obtain ⟨y,rfl⟩ := j.surjective x
    have hy := base y ((hj _ _).1 hx)
    have hz' := (hj _ _).2 hy
    rw [hzj] at hz'
    exact fun h => hzB (((hd _).1 h).2 _ hz')
  let L := liftSystem he hr
  let s : {p // L.admitted p} := ⟨exchangeEquiv h'.equiv disj,exchange_definable h' disj⟩
  let p : ℕ → {p // L.admitted p} := fun k => (L.next^[k]) s
  let f : ℕ → M ≃ M := fun k => j.trans (p k).val
  have hmem (k : ℕ) (x y : M) : E x y ↔ E (f k x) (f (k+1) y) := by
    change E x y ↔ E ((p k).val (j x)) ((p (k+1)).val (j y))
    have hn : p (k+1) = L.next (p k) := by simp [p,Function.iterate_succ_apply']
    rw [hn, L.next_mem, hj]
  let P : M → M := fun a => Classical.choose (positivePower_exists hpow hs a)
  let B : ℕ → M := fun k => (P^[k]) b
  have hB (k : ℕ) : PositivePower E (B (k+1)) (B k) := by
    change PositivePower E ((P^[k+1]) b) ((P^[k]) b)
    rw [Function.iterate_succ_apply']
    exact Classical.choose_spec (positivePower_exists hpow hs _)
  have h0 : B 0 = b := rfl
  have h1 : B 1 = d := he _ _ (fun z => (hB 0 z).trans (hd z).symm)
  have hshift (n : ℕ) : f (n+1) (B n) = B (n+1) := by
    induction n with
    | zero =>
      apply he
      intro z
      obtain ⟨x,rfl⟩ := (f 0).surjective z
      rw [← hmem, h0,h1]
      exact (hj x b).symm.trans (exchangeEquiv_maps h'.equiv disj (j x))
    | succ n ih =>
      apply he
      intro z
      obtain ⟨x,rfl⟩ := (f (n+1)).surjective z
      rw [← hmem,hB n,hB (n+1)]
      constructor
      · rintro ⟨⟨u,hu⟩,hsub⟩
        refine ⟨⟨f n u,(hmem n _ _).1 hu⟩,?_⟩
        intro w hw
        obtain ⟨v,rfl⟩ := (f n).surjective w
        rw [← hmem] at hw
        rw [← ih,← hmem]
        exact hsub v hw
      · rintro ⟨⟨u,hu⟩,hsub⟩
        obtain ⟨v,rfl⟩ := (f n).surjective u
        refine ⟨⟨v,(hmem n _ _).2 hu⟩,?_⟩
        intro w hw
        have h' := hsub (f n w) ((hmem n _ _).1 hw)
        rw [← ih,← hmem] at h'
        exact h'
  have hin (i : ℕ) : InhabitedSet E (B i) := by
    induction i with
    | zero =>
      obtain ⟨x,hx⟩ := ha
      exact ⟨code hp zero x,(hb _).2 ⟨x,hx,rfl⟩⟩
    | succ i ih =>
      exact ⟨B i,(hB i _).2 ⟨ih,fun _ h => h⟩⟩
  exact ⟨⟨⟨f,hmem⟩,B,hB,hshift,disjoint_chain hz base hB,hin⟩⟩

end Untagged
end StrictHomogeneity

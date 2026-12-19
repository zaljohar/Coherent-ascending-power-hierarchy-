import StrictHomogeneity.NonemptyChain

namespace StrictHomogeneity
namespace Untagged
open FirstOrder Language DefinableMaps ExactFO
variable {M : Type} {E : M → M → Prop}

structure Hierarchy (E : M → M → Prop) where
  P : ℕ → M
  F : M → M
  power : ∀ i, PositivePower E (P i) (P (i+1))
  disjoint : ∀ i j, i ≠ j → ∀ x, E x (P i) → ¬ E x (P j)
  range : ∀ i x, E x (P i) → E (F x) (P (i+1))
  injective : ∀ i x y, E x (P i) → E y (P i) → F x = F y → x = y
  surjective : ∀ i y, E y (P (i+1)) → ∃ x, E x (P i) ∧ F x = y
  image : ∀ i x, E x (P i) → ∀ y, E y (F x) ↔ ∃ z, E z x ∧ F z = y
  inhabited : InhabitedSet E (P 0)

abbrev L := lang ℕ
abbrev T (n : ℕ) := Tm ℕ n
abbrev A (n : ℕ) := BF ℕ n

def P {n} (i : ℕ) : T n := c i

def nonemptyFO {n} (a : T n) : A n := .ex (mem (v (Fin.last n)) (wk a))
def powerAx (i : ℕ) : A 0 := .all ((mem (v 0) (P i)).iff
  (nonemptyFO (v 0) ⊓ subFO (v 0) (P (i+1))))
def disjointAx (i j : ℕ) : A 0 := .all (.imp (mem (v 0) (P i)) (mem (v 0) (P j)).not)
def rangeAx (i : ℕ) : A 0 := .all (.imp (mem (v 0) (P i)) (mem (f (v 0)) (P (i+1))))
def injectAx (i : ℕ) : A 0 := .all (.all (.imp
  (mem (v 0) (P i) ⊓ (mem (v 1) (P i) ⊓ eq (f (v 0)) (f (v 1)))) (eq (v 0) (v 1))))
def surjectAx (i : ℕ) : A 0 := .all (.imp (mem (v 0) (P (i+1)))
  (.ex (mem (v 1) (P i) ⊓ eq (f (v 1)) (v 0))))
def imageAx (i : ℕ) : A 0 := .all (.imp (mem (v 0) (P i))
  (.all ((mem (v 1) (f (v 0))).iff
    (.ex (mem (v 2) (v 0) ⊓ eq (f (v 2)) (v 1))))))

inductive Axiom : A 0 → Prop where
  | ambient {φ} : φ ∈ ExactZF.ZF → Axiom (pure φ)
  | power (i : ℕ) : Axiom (powerAx i)
  | disjoint (i j : ℕ) : i ≠ j → Axiom (disjointAx i j)
  | range (i : ℕ) : Axiom (rangeAx i)
  | inject (i : ℕ) : Axiom (injectAx i)
  | surject (i : ℕ) : Axiom (surjectAx i)
  | image (i : ℕ) : Axiom (imageAx i)

/-- Exact requested theory; strengthened only for the model construction
by explicitly requiring P_0 to have an element. -/
def Theory : L.Theory := {σ | Axiom σ}
def NontrivialTheory : L.Theory := Theory ∪ {nonemptyFO (P 0)}

@[simp] theorem sat_nonemptyFO [L.Structure M] {n} (a : T n) (w : Fin n → M) :
    sat (nonemptyFO a) w ↔ InhabitedSet (rel (C := ℕ) M) (val a w) := by
  simp [nonemptyFO,InhabitedSet]
theorem eval_power [L.Structure M] (i : ℕ) :
    M ⊨ powerAx i ↔ PositivePower (rel (C := ℕ) M) (name M i) (name M (i+1)) := by
  simp [sentence_eval,powerAx,P,PositivePower,Fin.snoc]
theorem eval_disjoint [L.Structure M] (i j : ℕ) :
    M ⊨ disjointAx i j ↔ ∀ x, rel (C := ℕ) M x (name M i) → ¬ rel (C := ℕ) M x (name M j) := by
  simp [sentence_eval,disjointAx,P,Fin.snoc]
theorem eval_range [L.Structure M] (i : ℕ) :
    M ⊨ rangeAx i ↔ ∀ x, rel (C := ℕ) M x (name M i) →
      rel (C := ℕ) M (shift (C := ℕ) M x) (name M (i+1)) := by
  simp [sentence_eval,rangeAx,P,Fin.snoc]
theorem eval_inject [L.Structure M] (i : ℕ) :
    M ⊨ injectAx i ↔ ∀ x y, rel (C := ℕ) M x (name M i) → rel (C := ℕ) M y (name M i) →
      shift (C := ℕ) M x = shift (C := ℕ) M y → x = y := by
  simp [sentence_eval,injectAx,P,Fin.snoc]
theorem eval_surject [L.Structure M] (i : ℕ) :
    M ⊨ surjectAx i ↔ ∀ y, rel (C := ℕ) M y (name M (i+1)) →
      ∃ x, rel (C := ℕ) M x (name M i) ∧ shift (C := ℕ) M x = y := by
  simp [sentence_eval,surjectAx,P,Fin.snoc]
theorem eval_image [L.Structure M] (i : ℕ) :
    M ⊨ imageAx i ↔ ∀ x, rel (C := ℕ) M x (name M i) → ∀ y,
      rel (C := ℕ) M y (shift (C := ℕ) M x) ↔ ∃ z, rel (C := ℕ) M z x ∧ shift (C := ℕ) M z = y := by
  simp [sentence_eval,imageAx,P,Fin.snoc]

noncomputable def finiteF (C : PositiveChain E) (x : M) : M := by
  classical
  exact if h : ∃ k, E x (C.B (k+1)) then (C.f (Classical.choose h)).symm x else x

theorem finiteF_spec (C : PositiveChain E) (k : ℕ) (x : M) (hx : E x (C.B (k+1))) :
    finiteF C x = (C.f k).symm x := by
  classical
  let h : ∃ n, E x (C.B (n+1)) := ⟨k,hx⟩
  have hc : Classical.choose h = k := by
    by_contra hn
    exact C.disjoint _ _ (by omega : Classical.choose h+1 ≠ k+1) x (Classical.choose_spec h) hx
  unfold finiteF
  rw [dif_pos h,hc]

theorem down_mem (C : PositiveChain E) (k : ℕ) (x : M) :
    E x (C.B (k+1)) ↔ E ((C.f k).symm x) (C.B k) := by
  have h := C.mem k ((C.f k).symm x) (C.B k)
  rw [Equiv.apply_symm_apply,C.shift] at h
  exact h.symm

theorem finiteF_image (C : PositiveChain E) (k : ℕ) (x : M)
    (hx : E x (C.B (k+2))) (y : M) :
    E y (finiteF C x) ↔ ∃ z, E z x ∧ finiteF C z = y := by
  rw [finiteF_spec C (k+1) x hx]
  constructor
  · intro hy
    let z := C.f k y
    have hz : E z x := by
      have h := (C.mem k y ((C.f (k+1)).symm x)).1 hy
      simpa [z] using h
    have hzb := ((C.power (k+1) _).1 hx).2 _ hz
    exact ⟨z,hz,by rw [finiteF_spec C k z hzb]; exact (C.f k).symm_apply_apply y⟩
  · rintro ⟨z,hz,hzy⟩
    have hzb := ((C.power (k+1) _).1 hx).2 _ hz
    rw [finiteF_spec C k z hzb] at hzy
    rw [← hzy]
    apply (C.mem k _ _).2
    simpa using hz

noncomputable def finiteStructure (C : PositiveChain E) (N : ℕ) : L.Structure M :=
  ExactFO.structureOn E (fun i => C.B (N-i)) (finiteF C)

theorem finite_axiom (C : PositiveChain E) (hZF : ∀ φ ∈ ExactZF.ZF, φ.eval E Empty.elim Fin.elim0)
    {σ : A 0} (hσ : σ ∈ NontrivialTheory) :
    ∃ K : ℕ, ∀ N ≥ K, @Sentence.Realize L M (finiteStructure C N) σ := by
  rcases hσ with hσ|hσ
  · cases hσ with
    | ambient h =>
      refine ⟨0,fun N _ => ?_⟩
      letI := finiteStructure C N
      change M ⊨ ExactFO.pure _
      rw [eval_pure]
      exact hZF _ h
    | power i =>
      refine ⟨i+1,fun N hN => ?_⟩
      letI := finiteStructure C N
      change M ⊨ powerAx i
      rw [eval_power]
      change PositivePower E (C.B (N-i)) (C.B (N-(i+1)))
      rw [← show N-(i+1)+1=N-i by omega]
      exact C.power _
    | disjoint i j hij =>
      refine ⟨max i j,fun N hN => ?_⟩
      letI := finiteStructure C N
      change M ⊨ disjointAx i j
      rw [eval_disjoint]
      exact C.disjoint _ _ (by omega)
    | range i =>
      refine ⟨i+1,fun N hN => ?_⟩
      letI := finiteStructure C N
      change M ⊨ rangeAx i
      rw [eval_range]
      intro x hx
      change E x (C.B (N-i)) at hx
      change E (finiteF C x) (C.B (N-(i+1)))
      have h : N-(i+1)+1=N-i := by omega
      rw [← h] at hx
      rw [finiteF_spec C _ x hx]
      exact (down_mem C _ x).1 hx
    | inject i =>
      refine ⟨i+1,fun N hN => ?_⟩
      letI := finiteStructure C N
      change M ⊨ injectAx i
      rw [eval_inject]
      intro x y hx hy hxy
      change E x (C.B (N-i)) at hx
      change E y (C.B (N-i)) at hy
      change finiteF C x = finiteF C y at hxy
      have h : N-(i+1)+1=N-i := by omega
      rw [← h] at hx hy
      rw [finiteF_spec C _ x hx,finiteF_spec C _ y hy] at hxy
      exact (C.f _).symm.injective hxy
    | surject i =>
      refine ⟨i+1,fun N hN => ?_⟩
      letI := finiteStructure C N
      change M ⊨ surjectAx i
      rw [eval_surject]
      intro y hy
      change E y (C.B (N-(i+1))) at hy
      change ∃ x, E x (C.B (N-i)) ∧ finiteF C x = y
      let k := N-(i+1)
      have hx : E (C.f k y) (C.B (k+1)) := by
        apply (down_mem C k _).2
        simpa [k] using hy
      refine ⟨C.f k y,?_ ,?_⟩
      · rwa [← show k+1=N-i by dsimp [k]; omega]
      · rw [finiteF_spec C k _ hx,Equiv.symm_apply_apply]
    | image i =>
      refine ⟨i+2,fun N hN => ?_⟩
      letI := finiteStructure C N
      change M ⊨ imageAx i
      rw [eval_image]
      intro x hx y
      change E x (C.B (N-i)) at hx
      change E y (finiteF C x) ↔ ∃ z, E z x ∧ finiteF C z = y
      rw [← show N-(i+2)+2=N-i by omega] at hx
      exact finiteF_image C _ x hx y
  · have h : σ = nonemptyFO (P 0) := hσ
    subst σ
    refine ⟨0,fun N _ => ?_⟩
    letI := finiteStructure C N
    rw [sentence_eval,sat_nonemptyFO]
    exact C.inhabited N

theorem compactness [Nonempty M] (C : PositiveChain E)
    (hZF : ∀ φ ∈ ExactZF.ZF, φ.eval E Empty.elim Fin.elim0) :
    NontrivialTheory.IsSatisfiable := by
  apply FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable.2
  intro Δ hΔ
  obtain ⟨N,hN⟩ := finite_uniform_bound Δ
    (fun σ N => @Sentence.Realize L M (finiteStructure C N) σ)
    (fun σ hσ => finite_axiom C hZF (hΔ hσ))
  letI := finiteStructure C N
  haveI : M ⊨ (Δ : L.Theory) := ⟨fun σ hσ => hN N le_rfl σ hσ⟩
  exact FirstOrder.Language.Theory.Model.isSatisfiable M

theorem model_to_hierarchy (h : NontrivialTheory.IsSatisfiable) :
    ∃ (M : Type) (_ : Nonempty M) (E : M → M → Prop),
      (∀ φ ∈ ExactZF.ZF, φ.eval E Empty.elim Fin.elim0) ∧ Nonempty (Hierarchy E) := by
  obtain ⟨M⟩ := h
  have hreal {σ : A 0} (hσ : Axiom σ) : M ⊨ σ :=
    FirstOrder.Language.Theory.realize_sentence_of_mem NontrivialTheory (Or.inl hσ)
  have h0 : M ⊨ nonemptyFO (P 0) :=
    FirstOrder.Language.Theory.realize_sentence_of_mem NontrivialTheory (Or.inr rfl)
  refine ⟨M,inferInstance,rel (C := ℕ) M,?_,⟨⟨name M,shift (C := ℕ) M,?_,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · intro φ hφ
    exact (eval_pure φ).1 (hreal (.ambient hφ))
  · exact fun i => (eval_power i).1 (hreal (.power i))
  · exact fun i j h => (eval_disjoint i j).1 (hreal (.disjoint i j h))
  · exact fun i => (eval_range i).1 (hreal (.range i))
  · exact fun i => (eval_inject i).1 (hreal (.inject i))
  · exact fun i => (eval_surject i).1 (hreal (.surject i))
  · exact fun i => (eval_image i).1 (hreal (.image i))
  · rw [sentence_eval,sat_nonemptyFO] at h0
    simpa [P] using h0

end Untagged
end StrictHomogeneity

import StrictHomogeneity.Typing

namespace StrictHomogeneity

def Extensional {M : Type*} (E : M → M → Prop) : Prop :=
  ∀ a b, (∀ u, E u a ↔ E u b) → a = b

def HasSingletons {M : Type*} (E : M → M → Prop) : Prop :=
  ∀ a, ∃ s, ∀ u, E u s ↔ u = a

def IsPowerSet {M : Type*} (E : M → M → Prop) (a b : M) : Prop :=
  ∀ z, E z a ↔ ∀ u, E u z → E u b

def Tower {M : Type*} (E : M → M → Prop) (A : ℕ → M) : Prop :=
  ∀ i, IsPowerSet E (A i) (A (i + 1))

def UnionGraph {M : Type*} (E : M → M → Prop) (out inp : M) : Prop :=
  ∀ u, E u out ↔ ∃ v, E v inp ∧ E u v

def UnionIter {M : Type*} (E : M → M → Prop) : ℕ → M → M → Prop
  | 0, out, inp => out = inp
  | k + 1, out, inp => ∃ u, UnionGraph E u inp ∧ UnionIter E k out u

theorem unionGraph_power {M : Type*} {E : M → M → Prop} (hs : HasSingletons E)
    {a b : M} (hp : IsPowerSet E a b) : UnionGraph E b a := by
  intro u
  constructor
  · intro hu
    obtain ⟨s, hs⟩ := hs u
    refine ⟨s, (hp s).2 ?_, (hs u).2 rfl⟩
    intro v hv
    exact (hs v).1 hv ▸ hu
  · rintro ⟨v, hv, huv⟩
    exact (hp v).1 hv u huv

theorem unionGraph_unique {M : Type*} {E : M → M → Prop} (he : Extensional E)
    {a b c : M} (h₁ : UnionGraph E a c) (h₂ : UnionGraph E b c) : a = b :=
  he a b (fun u => (h₁ u).trans (h₂ u).symm)

theorem unionIter_tower {M : Type*} {E : M → M → Prop} {A : ℕ → M}
    (he : Extensional E) (hs : HasSingletons E) (hA : Tower E A) (k i : ℕ) (x : M) :
    UnionIter E k x (A i) ↔ x = A (i + k) := by
  induction k generalizing i with
  | zero => simp [UnionIter]
  | succ k ih =>
      change (∃ u, UnionGraph E u (A i) ∧ UnionIter E k x u) ↔ _
      have hg := unionGraph_power hs (hA i)
      constructor
      · rintro ⟨u, hu, hx⟩
        have hu' : u = A (i + 1) := unionGraph_unique he hu hg
        subst u
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (ih (i + 1)).1 hx
      · intro hx
        refine ⟨A (i + 1), hg, (ih (i + 1)).2 ?_⟩
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hx

namespace Fml

@[simp] theorem eval_unionGraph {M : Type*} (E : M → M → Prop)
    (v : Fin n → M) (out inp : Fin n) :
    (unionGraph out inp).eval E Empty.elim v ↔ UnionGraph E (v out) (v inp) := by
  simp [unionGraph, eval, Atom.eval, UnionGraph]

@[simp] theorem eval_unions {M : Type*} (E : M → M → Prop)
    (k : ℕ) : ∀ {n} (v : Fin n → M) (out inp : Fin n),
    (unions k out inp).eval E Empty.elim v ↔ UnionIter E k (v out) (v inp) := by
  induction k with
  | zero => intros; rfl
  | succ k ih => intros; simp [unions, ih, UnionIter]

theorem eval_lift {M : Type*} (E : M → M → Prop) (φ : Fml Empty 1)
    (k : ℕ) (a : M) :
    (lift φ k).eval E Empty.elim (fun _ => a) ↔
      ∃ x, UnionIter E k x a ∧ φ.eval E Empty.elim (fun _ => x) := by
  simp [lift, Fin.snoc, Function.comp_def]

theorem eval_lift_tower {M : Type*} {E : M → M → Prop} {A : ℕ → M}
    (he : Extensional E) (hs : HasSingletons E) (hA : Tower E A)
    (φ : Fml Empty 1) (k i : ℕ) :
    (lift φ k).eval E Empty.elim (fun _ => A i) ↔
      φ.eval E Empty.elim (fun _ => A (i + k)) := by
  simp [eval_lift, unionIter_tower he hs hA]

end Fml

def Homogeneous {M : Type*} (E : M → M → Prop) (A : ℕ → M)
    (P : Fml Empty 1 → Prop) : Prop :=
  ∀ φ, P φ → ∀ i,
    φ.eval E Empty.elim (fun _ => A i) ↔ φ.eval E Empty.elim (fun _ => A (i + 1))

/-- Each unrestricted stratified formula is homogeneous on a tail of the ORIGINAL tower. -/
theorem eventual_homogeneity {M : Type*} {E : M → M → Prop} {A : ℕ → M}
    (he : Extensional E) (hs : HasSingletons E) (hA : Tower E A)
    (hH : Homogeneous E A StrictPredicative) {φ : Fml Empty 1} (hφ : Stratified φ) :
    ∃ k : ℕ, ∀ n, k ≤ n →
      (φ.eval E Empty.elim (fun _ => A n) ↔
       φ.eval E Empty.elim (fun _ => A (n + 1))) := by
  obtain ⟨k, _, hk⟩ := Fml.exists_strict_lift hφ
  refine ⟨k, fun n hn => ?_⟩
  have h := hH (Fml.lift φ k) hk (n - k)
  rw [Fml.eval_lift_tower he hs hA, Fml.eval_lift_tower he hs hA] at h
  have h₁ : n - k + k = n := Nat.sub_add_cancel hn
  have h₂ : n - k + 1 + k = n + 1 := by omega
  simpa only [h₁, h₂] using h

end StrictHomogeneity

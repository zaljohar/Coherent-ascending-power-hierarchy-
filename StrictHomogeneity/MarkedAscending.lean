import StrictHomogeneity.WeakBoffa
import StrictHomogeneity.InternalFibers

namespace StrictHomogeneity.Marked
open DefinableMaps CoherentTagged Untagged
variable {M : Type} {E : M → M → Prop}

structure Hierarchy (E : M → M → Prop) where
  P : ℕ → M
  e : ℕ → M -- e n represents empty at P_(n+1)
  step : (n : ℕ) → {x // E x (P n)} ≃ {x // E x (P (n+1))}
  represent : ∀ n a, (∀ x, E x a → E x (P n)) →
    ∃ y, E y (P (n+1)) ∧ ∀ x, E x (P n) → (E x y ∧ y ≠ e n ↔ E x a)
  ext : ∀ n a b, E a (P (n+1)) → E b (P (n+1)) →
    (∀ x, E x (P n) → (E x a ∧ a ≠ e n ↔ E x b ∧ b ≠ e n)) → a = b
  coherent : ∀ n (x : {x // E x (P n)}) (y : {y // E y (P (n+1))}),
    (E (step n x).val (step (n+1) y).val ∧ (step (n+1) y).val ≠ e (n+1)) ↔
    (E x.val y.val ∧ y.val ≠ e n)

namespace Hierarchy
variable (H : Hierarchy E)
def Carrier (n : ℕ) := {x // E x (H.P n)}
noncomputable def walk : (n : ℕ) → H.Carrier 0 ≃ H.Carrier n
  | 0 => Equiv.refl _
  | n+1 => (walk n).trans (H.step n)

def collapsed (x y : H.Carrier 0) : Prop :=
  E x.val (H.step 0 y).val ∧ (H.step 0 y).val ≠ H.e 0

theorem walk_mem (n : ℕ) (x y : H.Carrier 0) :
    (E (H.walk n x).val (H.walk (n+1) y).val ∧ (H.walk (n+1) y).val ≠ H.e n) ↔ H.collapsed x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (H.coherent n (H.walk n x) (H.walk (n+1) y)).trans ih

theorem extensionality : Extensional H.collapsed := by
  intro a b hab
  apply (H.step 0).injective
  apply Subtype.ext
  exact H.ext 0 _ _ (H.step 0 a).property (H.step 0 b).property (fun x hx => hab ⟨x,hx⟩)
theorem predication {n : ℕ} {φ : Fml Empty n} {ρ : Fin n → ℤ}
    (h : Typed none φ ρ) :
    ∃ lower : ℤ, ∀ b : ℤ, lower ≤ b → (∀ i, 0 ≤ ρ i + b) →
      ∃ ψ : Fml M n, ∀ w : Fin n → H.Carrier 0,
        ψ.eval E id (fun i => (H.walk (ρ i+b).toNat (w i)).val) ↔
          φ.eval H.collapsed Empty.elim w := by
  induction φ with
  | bot => exact ⟨0,fun _ _ _ => ⟨.bot,fun _ => Iff.rfl⟩⟩
  | equal a c =>
    cases a with
    | constant c => exact c.elim
    | var i =>
      cases c with
      | constant c => exact c.elim
      | var j =>
        have ht : ρ i = ρ j := h
        refine ⟨0,fun b _ _ => ⟨.equal (.var i) (.var j),fun w => ?_⟩⟩
        simp only [Fml.eval,Atom.eval]
        rw [ht]
        exact ⟨fun h => (H.walk _).injective (Subtype.ext h),fun h => congrArg (fun x => (H.walk (ρ j+b).toNat x).val) h⟩
  | mem a c =>
    cases a with
    | constant c => exact c.elim
    | var i =>
      cases c with
      | constant c => exact c.elim
      | var j =>
        have ht : ρ j = ρ i + 1 := h
        refine ⟨0,fun b _ hb => ⟨Fml.conj (.mem (.var i) (.var j)) (.neg (.equal (.var j) (.constant (H.e (ρ i+b).toNat)))),fun w => ?_⟩⟩
        have ht' : (ρ j+b).toNat = (ρ i+b).toNat+1 := by have := hb i; omega
        simp only [Fml.eval_conj,Fml.eval_neg,Fml.eval,Atom.eval]
        rw [ht']
        exact H.walk_mem _ _ _
  | imp a c iha ihc =>
    obtain ⟨l,hl⟩ := iha h.1
    obtain ⟨m,hm⟩ := ihc h.2
    refine ⟨max l m,fun b hb hn => ?_⟩
    obtain ⟨p,hp⟩ := hl b (le_trans (le_max_left _ _) hb) hn
    obtain ⟨q,hq⟩ := hm b (le_trans (le_max_right _ _) hb) hn
    exact ⟨.imp p q,fun w => imp_congr (hp w) (hq w)⟩
  | @all n φ ih =>
    obtain ⟨t,_,hφ⟩ := h
    obtain ⟨l,hl⟩ := ih hφ
    refine ⟨max l (-t),fun b hb hn => ?_⟩
    have ht : 0 ≤ t+b := by have := le_trans (le_max_right l (-t)) hb; omega
    have hbb : ∀ i, 0 ≤ Fin.snoc (α := fun _ => ℤ) ρ t i + b := by
      intro i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hn,ht]
    obtain ⟨ψ,hψ⟩ := hl b (le_trans (le_max_left _ _) hb) hbb
    let k := (t+b).toNat
    refine ⟨.all (.imp (.mem (.var (Fin.last n)) (.constant (H.P k))) ψ),fun w => ?_⟩
    have hw (a : H.Carrier 0) :
        (fun i => (H.walk (Fin.snoc (α := fun _ => ℤ) ρ t i+b).toNat (Fin.snoc (α := fun _ => H.Carrier 0) w a i)).val) =
        Fin.snoc (fun i => (H.walk (ρ i+b).toNat (w i)).val) (H.walk k a).val := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]
        exact congrArg (fun t : ℤ => (H.walk (t+b).toNat a).val) (Fin.snoc_last (α := fun _ => ℤ) t ρ)
      · simp only [Fin.snoc_castSucc]
        exact congrArg (fun t : ℤ => (H.walk (t+b).toNat (w j)).val) (Fin.snoc_castSucc (α := fun _ => ℤ) t ρ j)
    simp only [Fml.eval,Atom.eval,Fin.snoc_last,id_eq]
    constructor
    · intro hh a
      apply (hψ (Fin.snoc w a)).1
      rw [hw]
      exact hh _ (H.walk k a).property
    · intro hh x hx
      obtain ⟨a,ha⟩ := (H.walk k).surjective ⟨x,hx⟩
      have hh' := (hψ (Fin.snoc w a)).2 (hh a)
      rw [hw,ha] at hh'
      exact hh'

theorem comprehension [Nonempty M] (sep : PureSeparation E)
    (n : ℕ) (φ : Fml Empty (n+1)) (h : ∃ ρ, Typed none φ ρ)
    (w : Fin n → H.Carrier 0) :
    ∃ a : H.Carrier 0, ∀ x, H.collapsed x a ↔ φ.eval H.collapsed Empty.elim (Fin.snoc w x) := by
  obtain ⟨ρ,hρ⟩ := h
  obtain ⟨c,hc⟩ := H.predication hρ
  let b := max c (∑ i : Fin (n+1), |ρ i|)
  have hb (i : Fin (n+1)) : 0 ≤ ρ i+b := by
    have hsum : |ρ i| ≤ ∑ j : Fin (n+1), |ρ j| :=
      Finset.single_le_sum (f := fun j : Fin (n+1) => |ρ j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have hab := neg_le_abs (ρ i)
    have hh : (∑ i : Fin (n+1), |ρ i|) ≤ b := le_max_right _ _
    omega
  obtain ⟨ψ,hψ⟩ := hc b (le_max_left _ _) hb
  let k := (ρ (Fin.last n)+b).toNat
  let s : Fin (n+1) → Atom M 1 := Fin.lastCases (.var 0)
    (fun i => .constant (H.walk (ρ i.castSucc+b).toNat (w i)).val)
  obtain ⟨a,ha⟩ := CoherentTagged.Hierarchy.paramSeparation sep (substFml ψ s) (H.P k)
  obtain ⟨y,hka,hy⟩ := H.represent k a (fun x hx => (ha x).1 hx |>.1)
  let u := (H.walk (k+1)).symm ⟨y,hka⟩
  have hu : (H.walk (k+1) u).val = y := congrArg Subtype.val ((H.walk (k+1)).apply_symm_apply ⟨y,hka⟩)
  refine ⟨u,fun x => ?_⟩
  have hmem := H.walk_mem k x u
  rw [hu,hy _ (H.walk k x).property,ha] at hmem
  have heval := eval_substFml (E := E) ψ s ![(H.walk k x).val]
  have hvals : (fun i => (s i).eval id ![(H.walk k x).val]) =
      (fun i => (H.walk (ρ i+b).toNat (Fin.snoc (α := fun _ => H.Carrier 0) w x i)).val) := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [s,Atom.eval,k]
  rw [hvals] at heval
  exact hmem.symm.trans (⟨fun h => (heval.trans (hψ _)).1 h.2,
    fun h => ⟨(H.walk k x).property,(heval.trans (hψ _)).2 h⟩⟩)

end Hierarchy
end StrictHomogeneity.Marked

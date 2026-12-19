import StrictHomogeneity.NonemptyHierarchy
namespace StrictHomogeneity
namespace Untagged
open DefinableMaps
variable {M : Type} {E : M → M → Prop}

namespace Hierarchy
variable (H : Hierarchy E)
def Payload (i : ℕ) := {x // E x (H.P i)}
def step (i : ℕ) : H.Payload i → H.Payload (i+1) :=
  fun p => ⟨H.F p.val,H.range _ _ p.property⟩
theorem step_bijective (i : ℕ) : Function.Bijective (H.step i) := by
  constructor
  · intro x y h
    exact Subtype.ext (H.injective i _ _ x.property y.property (congrArg Subtype.val h))
  · intro y
    obtain ⟨x,hx,hxy⟩ := H.surjective i _ y.property
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
noncomputable def walk : (i : ℕ) → H.Payload 0 ≃ H.Payload i
  | 0 => Equiv.refl _
  | i+1 => (walk i).trans (Equiv.ofBijective (H.step i) (H.step_bijective i))
def collapsed (x y : H.Payload 0) : Prop := E (H.step 0 x).val y.val

theorem coherent (i : ℕ) (x : H.Payload (i+1)) (y : H.Payload i) :
    E x.val y.val ↔ E (H.F x.val) (H.F y.val) := by
  rw [H.image i _ y.property]
  constructor
  · intro h
    exact ⟨_,h,rfl⟩
  · rintro ⟨z,hz,hzx⟩
    have hzb := ((H.power i _).1 y.property).2 _ hz
    have h := H.injective (i+1) _ _ hzb x.property hzx
    rwa [← h]

theorem walk_mem (i : ℕ) (x y : H.Payload 0) :
    E (H.walk (i+1) x).val (H.walk i y).val ↔ H.collapsed x y := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change E (H.F (H.walk (i+1) x).val) (H.F (H.walk i y).val) ↔ _
    exact (H.coherent i _ _).symm.trans ih

theorem no_empty (y : H.Payload 0) : ∃ x, H.collapsed x y := by
  obtain ⟨z,hz⟩ := ((H.power 0 _).1 y.property).1
  have hzb := ((H.power 0 _).1 y.property).2 _ hz
  obtain ⟨x,hx⟩ := (H.step_bijective 0).2 ⟨z,hzb⟩
  exact ⟨x,by unfold collapsed; rw [hx]; exact hz⟩

theorem extensionality (he : Extensional E) : Extensional H.collapsed := by
  intro a b hab
  apply Subtype.ext
  apply he
  intro z
  constructor
  · intro hz
    have hzb := ((H.power 0 _).1 a.property).2 _ hz
    obtain ⟨x,hx⟩ := (H.step_bijective 0).2 ⟨z,hzb⟩
    have hh := (hab x).1 (by unfold collapsed; rw [hx]; exact hz)
    unfold collapsed at hh
    rwa [hx] at hh
  · intro hz
    have hzb := ((H.power 0 _).1 b.property).2 _ hz
    obtain ⟨x,hx⟩ := (H.step_bijective 0).2 ⟨z,hzb⟩
    have hh := (hab x).2 (by unfold collapsed; rw [hx]; exact hz)
    unfold collapsed at hh
    rwa [hx] at hh

theorem predication {n : ℕ} {φ : Fml Empty n} {ρ : Fin n → ℤ} {b : ℤ}
    (h : Typed (some b) φ ρ) (hb : ∀ i, ρ i < b) :
    ∃ ψ : Fml M n, ∀ w : Fin n → H.Payload 0,
      ψ.eval E id (fun i => (H.walk (b-ρ i).toNat (w i)).val) ↔
        φ.eval H.collapsed Empty.elim w := by
  induction φ with
  | bot => exact ⟨.bot,fun _ => Iff.rfl⟩
  | equal a c =>
    cases a with
    | constant c => exact c.elim
    | var i =>
      cases c with
      | constant c => exact c.elim
      | var j =>
        have ht : ρ i = ρ j := h
        refine ⟨.equal (.var i) (.var j),fun w => ?_⟩
        simp only [Fml.eval,Atom.eval]
        rw [ht]
        exact ⟨fun h => (H.walk _).injective (Subtype.ext h),fun h => congrArg (fun x => (H.walk (b-ρ j).toNat x).val) h⟩
  | mem a c =>
    cases a with
    | constant c => exact c.elim
    | var i =>
      cases c with
      | constant c => exact c.elim
      | var j =>
        have ht : ρ j = ρ i + 1 := h
        have ht' : (b-ρ i).toNat = (b-ρ j).toNat+1 := by
          have := hb j
          omega
        refine ⟨.mem (.var i) (.var j),fun w => ?_⟩
        simp only [Fml.eval,Atom.eval]
        rw [ht']
        exact H.walk_mem _ _ _
  | imp a c iha ihc =>
    obtain ⟨p,hp⟩ := iha h.1 hb
    obtain ⟨q,hq⟩ := ihc h.2 hb
    exact ⟨.imp p q,fun w => imp_congr (hp w) (hq w)⟩
  | @all n φ ih =>
    obtain ⟨t,ht,hφ⟩ := h
    have ht' : t < b := ht
    have hbb : ∀ i, Fin.snoc (α := fun _ => ℤ) ρ t i < b := by
      intro i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hb,ht']
    obtain ⟨ψ,hψ⟩ := ih hφ hbb
    let k := (b-t).toNat
    refine ⟨.all (.imp (.mem (.var (Fin.last n)) (.constant (H.P k))) ψ),fun w => ?_⟩
    have hw (a : H.Payload 0) :
        (fun i => (H.walk (b-Fin.snoc (α := fun _ => ℤ) ρ t i).toNat (Fin.snoc (α := fun _ => H.Payload 0) w a i)).val) =
        Fin.snoc (fun i => (H.walk (b-ρ i).toNat (w i)).val) (H.walk k a).val := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]
        exact congrArg (fun t : ℤ => (H.walk (b-t).toNat a).val) (Fin.snoc_last (α := fun _ => ℤ) t ρ)
      · simp only [Fin.snoc_castSucc]
        exact congrArg (fun t : ℤ => (H.walk (b-t).toNat (w j)).val) (Fin.snoc_castSucc (α := fun _ => ℤ) t ρ j)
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

theorem paramSeparation [Nonempty M] (sep : PureSeparation E) (φ : Fml M 1) (a : M) :
    ∃ c, ∀ x, E x c ↔ E x a ∧ φ.eval E id ![x] := by
  let ψ : Fml M 2 := φ.rename (fun _ => 1)
  obtain ⟨k,θ,p,hθ⟩ := eliminate_params (E := E) ψ
  obtain ⟨c,hc⟩ := sep (k+1) θ a (Fin.snoc p a)
  refine ⟨c,fun x => ?_⟩
  rw [hc x,hθ]
  rw [Fml.eval_rename]
  have hv : ![a,x] ∘ (fun _ : Fin 1 => (1 : Fin 2)) = ![x] := by
    funext i; fin_cases i; rfl
  rw [hv]

/-- Full comprehension on the collapsed payload presentation. -/
theorem comprehension [Nonempty M] (sep : PureSeparation E)
    (n : ℕ) (φ : Fml Empty (n+1)) (h : ∃ ρ, Typed none φ ρ)
    (w : Fin n → H.Payload 0) (hne : ∃ x, φ.eval H.collapsed Empty.elim (Fin.snoc w x)) :
    ∃ a : H.Payload 0, ∀ x, H.collapsed x a ↔ φ.eval H.collapsed Empty.elim (Fin.snoc w x) := by
  obtain ⟨ρ,hρ⟩ := h
  obtain ⟨c,hc⟩ := typed_bound hρ
  let b := max c (1 + ∑ i : Fin (n+1), |ρ i|)
  have hb (i : Fin (n+1)) : ρ i < b := by
    have hsum : |ρ i| ≤ ∑ j : Fin (n+1), |ρ j| :=
      Finset.single_le_sum (f := fun j : Fin (n+1) => |ρ j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have hab := le_abs_self (ρ i)
    dsimp [b]
    omega
  have htyped : Typed (some b) φ ρ :=
    typed_mono (fun t ht => by have hcb : c ≤ b := le_max_left _ _; exact lt_of_lt_of_le ht hcb) hc
  obtain ⟨ψ,hψ⟩ := H.predication htyped hb
  let k := (b-ρ (Fin.last n)).toNat
  have hk : 0 < k := by have := hb (Fin.last n); dsimp [k]; omega
  let s : Fin (n+1) → Atom M 1 := Fin.lastCases (.var 0)
    (fun i => .constant (H.walk (b-ρ i.castSucc).toNat (w i)).val)
  obtain ⟨a,ha⟩ := paramSeparation sep (substFml ψ s) (H.P k)
  have hvals (x : H.Payload 0) :
      (fun i => (s i).eval id ![(H.walk k x).val]) =
      (fun i => (H.walk (b-ρ i).toNat (Fin.snoc (α := fun _ => H.Payload 0) w x i)).val) := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [s,Atom.eval,k]
  have hka : E a (H.P (k-1)) := by
    apply (H.power (k-1) a).2
    refine ⟨?_,?_⟩
    · obtain ⟨x,hx⟩ := hne
      refine ⟨(H.walk k x).val,(ha _).2 ⟨(H.walk k x).property,?_⟩⟩
      rw [eval_substFml,hvals]
      exact (hψ _).2 hx
    · intro x hx
      have hx' := (ha x).1 hx |>.1
      rwa [show k-1+1=k by omega]
  let u := (H.walk (k-1)).symm ⟨a,hka⟩
  have hu : (H.walk (k-1) u).val = a := congrArg Subtype.val ((H.walk (k-1)).apply_symm_apply ⟨a,hka⟩)
  refine ⟨u,fun x => ?_⟩
  have hmem := H.walk_mem (k-1) x u
  rw [show k-1+1=k by omega,hu,ha] at hmem
  have heval := eval_substFml (E := E) ψ s ![(H.walk k x).val]
  rw [hvals x] at heval
  exact hmem.symm.trans (⟨fun h => (heval.trans (hψ _)).1 h.2,
    fun h => ⟨(H.walk k x).property,(heval.trans (hψ _)).2 h⟩⟩)


end Hierarchy

/-- NF with no empty object: extensionality, universal nonemptiness,
stratified comprehension whenever the extension is nonempty. -/
structure NF0Model {D : Type} (R : D → D → Prop) : Prop where
  inhabited : Nonempty D
  extensionality : Extensional R
  no_empty : ∀ y, ∃ x, R x y
  comprehension : ∀ n (φ : Fml Empty (n+1)), (∃ ρ, Typed none φ ρ) →
    ∀ w : Fin n → D, (∃ x, φ.eval R Empty.elim (Fin.snoc w x)) →
      ∃ a, ∀ x, R x a ↔ φ.eval R Empty.elim (Fin.snoc w x)

theorem Hierarchy.NF0 [Nonempty M] (H : Hierarchy E) (he : Extensional E)
    (sep : PureSeparation E) : NF0Model H.collapsed := by
  obtain ⟨x,hx⟩ := H.inhabited
  exact ⟨⟨⟨x,hx⟩⟩,H.extensionality he,H.no_empty,H.comprehension sep⟩

theorem theory_to_NF0 (h : NontrivialTheory.IsSatisfiable) :
    ∃ (M : Type) (_ : Nonempty M) (E : M → M → Prop),
      (∀ φ ∈ ExactZF.ZF, φ.eval E Empty.elim Fin.elim0) ∧
        ∃ H : Hierarchy E, NF0Model H.collapsed := by
  obtain ⟨M,hne,E,hZF,⟨H⟩⟩ := model_to_hierarchy h
  letI := hne
  have he : Extensional E := by
    simpa [extensionalitySentence,Fml.eval,Atom.eval,Fin.snoc,Extensional] using hZF _ ExactZF.Axiom.ext
  exact ⟨M,hne,E,hZF,H,H.NF0 he (pureSeparation_of_axioms ExactZF.ZF (fun n φ => ExactZF.Axiom.separation n φ) hZF)⟩

end Untagged
end StrictHomogeneity

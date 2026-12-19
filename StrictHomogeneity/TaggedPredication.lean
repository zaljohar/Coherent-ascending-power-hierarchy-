import StrictHomogeneity.CoherentTagged

namespace StrictHomogeneity
namespace CoherentTagged
open DefinableMaps
variable {M : Type} {E : M → M → Prop}

namespace Hierarchy
variable (H : Hierarchy E)

def Payload (i : ℕ) := {x // E x (H.P i)}
def Carrier (i : ℕ) := {x // E x (H.B i)}

noncomputable def tag (i : ℕ) : H.Payload i → H.Carrier i :=
  fun p => ⟨ordered H.hp p.val (H.level i), (H.tagged _ _).2 ⟨p.val,p.property,rfl⟩⟩
theorem tag_bijective (i : ℕ) : Function.Bijective (H.tag i) := by
  constructor
  · intro x y h
    have hh : ordered H.hp x.val (H.level i) = ordered H.hp y.val (H.level i) := congrArg Subtype.val h
    exact Subtype.ext (H.tag_inj (i := i) (j := i) hh).1
  · intro y
    obtain ⟨p,hp,hh⟩ := (H.tagged i y.val).1 y.property
    exact ⟨⟨p,hp⟩,Subtype.ext hh.symm⟩

noncomputable def tagEquiv (i : ℕ) : H.Payload i ≃ H.Carrier i :=
  Equiv.ofBijective (H.tag i) (H.tag_bijective i)

def step (i : ℕ) : H.Payload i → H.Payload (i+1) :=
  fun p => ⟨H.down i p.val,(H.down_tier i p.val).1 p.property⟩

theorem step_bijective (i : ℕ) : Function.Bijective (H.step i) := by
  constructor
  · intro x y h
    exact Subtype.ext ((H.down_bijective i).1 (congrArg Subtype.val h))
  · intro y
    obtain ⟨x,hx⟩ := (H.down_bijective i).2 y.val
    exact ⟨⟨x,(H.down_tier i x).2 (hx.symm ▸ y.property)⟩,Subtype.ext hx⟩

noncomputable def walk : (i : ℕ) → H.Payload 0 ≃ H.Payload i
  | 0 => Equiv.refl _
  | i+1 => (walk i).trans (Equiv.ofBijective (H.step i) (H.step_bijective i))

def collapsed (x y : H.Payload 0) : Prop := E (H.step 0 x).val y.val

theorem walk_mem (i : ℕ) (x y : H.Payload 0) :
    E (H.walk (i+1) x).val (H.walk i y).val ↔ H.collapsed x y := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change E (H.down (i+1) (H.walk (i+1) x).val) (H.down i (H.walk i y).val) ↔ _
    exact (H.down_coherent i _ _).symm.trans ih

theorem walk_is_F (i : ℕ) (x : H.Payload 0) :
    (H.tag i (H.walk i x)).val = H.F^[i] (H.tag 0 x).val := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← ih]
    change ordered H.hp (H.down i (H.walk i x).val) (H.level (i+1)) =
      H.F (ordered H.hp (H.walk i x).val (H.level i))
    exact (H.F_spec i _ (H.walk i x).property).symm

def collapsedTagged (x y : H.Carrier 0) : Prop := H.TaggedMem (H.F x.val) y.val

theorem collapse_tag (x y : H.Payload 0) :
    H.collapsedTagged (H.tag 0 x) (H.tag 0 y) ↔ H.collapsed x y := by
  unfold collapsedTagged
  change H.TaggedMem (H.F (ordered H.hp x.val (H.level 0))) (ordered H.hp y.val (H.level 0)) ↔ _
  rw [H.F_spec 0 _ x.property, H.taggedMem_iff]
  rfl

/-- A uniform ambient pure formula for arbitrary stratified predication.
The finite upper type bound b ensures every represented tier index is
positive, leaving an enclosing tier for the comprehension object. -/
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
    (w : Fin n → H.Payload 0) :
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
  have hka : E a (H.P (k-1)) := by
    apply (H.power (k-1) a).2
    intro x hx
    have hx' := (ha x).1 hx |>.1
    rwa [show k-1+1=k by omega]
  let u := (H.walk (k-1)).symm ⟨a,hka⟩
  have hu : (H.walk (k-1) u).val = a := congrArg Subtype.val ((H.walk (k-1)).apply_symm_apply ⟨a,hka⟩)
  refine ⟨u,fun x => ?_⟩
  have hmem := H.walk_mem (k-1) x u
  rw [show k-1+1=k by omega,hu,ha] at hmem
  have heval := eval_substFml (E := E) ψ s ![(H.walk k x).val]
  have hvals : (fun i => (s i).eval id ![(H.walk k x).val]) =
      (fun i => (H.walk (b-ρ i).toNat (Fin.snoc (α := fun _ => H.Payload 0) w x i)).val) := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [s,Atom.eval,k]
  rw [hvals] at heval
  exact hmem.symm.trans (⟨fun h => (heval.trans (hψ _)).1 h.2,
    fun h => ⟨(H.walk k x).property,(heval.trans (hψ _)).2 h⟩⟩)

/-- Full comprehension is transferred to the actual tagged B_0, not just
to a payload-only isomorphic presentation. -/
theorem eval_tag {n : ℕ} (φ : Fml Empty n) (w : Fin n → H.Payload 0) :
    φ.eval H.collapsedTagged Empty.elim (H.tag 0 ∘ w) ↔ φ.eval H.collapsed Empty.elim w := by
  induction φ with
  | bot => rfl
  | equal a b =>
    cases a with
    | constant c => exact c.elim
    | var i =>
      cases b with
      | constant c => exact c.elim
      | var j =>
        simp only [Fml.eval,Atom.eval,Function.comp_apply]
        exact (H.tag_bijective 0).1.eq_iff
  | mem a b =>
    cases a with
    | constant c => exact c.elim
    | var i =>
      cases b with
      | constant c => exact c.elim
      | var j => exact H.collapse_tag _ _
  | imp a b ha hb => exact imp_congr (ha w) (hb w)
  | all φ ih =>
    simp only [Fml.eval]
    have hv (a : H.Payload 0) : H.tag 0 ∘ Fin.snoc w a = Fin.snoc (H.tag 0 ∘ w) (H.tag 0 a) := by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Function.comp_def]
    constructor
    · intro h a
      apply (ih (Fin.snoc w a)).1
      rw [hv]; exact h _
    · intro h x
      obtain ⟨a,rfl⟩ := (H.tag_bijective 0).2 x
      rw [← hv]; exact (ih (Fin.snoc w a)).2 (h a)

theorem tagged_comprehension [Nonempty M] (sep : PureSeparation E)
    (n : ℕ) (φ : Fml Empty (n+1)) (h : ∃ ρ, Typed none φ ρ) (w : Fin n → H.Carrier 0) :
    ∃ a : H.Carrier 0, ∀ x, H.collapsedTagged x a ↔ φ.eval H.collapsedTagged Empty.elim (Fin.snoc w x) := by
  let u : Fin n → H.Payload 0 := fun i => (H.tagEquiv 0).symm (w i)
  have hu : H.tag 0 ∘ u = w := by
    funext i
    exact (H.tagEquiv 0).apply_symm_apply (w i)
  obtain ⟨a,ha⟩ := H.comprehension sep n φ h u
  refine ⟨H.tag 0 a,fun x => ?_⟩
  obtain ⟨z,rfl⟩ := (H.tag_bijective 0).2 x
  have hv : H.tag 0 ∘ Fin.snoc u z = Fin.snoc w (H.tag 0 z) := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Function.comp_def]
    · simpa [Function.comp_def] using congrFun hu j
  have hφ := H.eval_tag φ (Fin.snoc u z)
  rw [hv] at hφ
  exact (H.collapse_tag z a).trans ((ha z).trans hφ.symm)

theorem tagged_extensionality (he : Extensional E) : Extensional H.collapsedTagged := by
  intro x y h
  apply Subtype.ext
  apply H.tier_extensional he 0 x.val y.val x.property y.property
  intro z hz
  obtain ⟨w,hw,hwz⟩ := H.F_surj 0 z hz
  exact hwz ▸ h ⟨w,hw⟩

end Hierarchy
end CoherentTagged
end StrictHomogeneity

#print axioms StrictHomogeneity.CoherentTagged.Hierarchy.predication
#print axioms StrictHomogeneity.CoherentTagged.Hierarchy.tagged_comprehension
#print axioms StrictHomogeneity.CoherentTagged.Hierarchy.tagged_extensionality

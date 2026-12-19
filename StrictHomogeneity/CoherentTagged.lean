import StrictHomogeneity.Main

namespace StrictHomogeneity
open FirstOrder Language
open DefinableMaps

namespace CoherentTagged
variable {M : Type} {E : M → M → Prop}

def HasUnions (E : M → M → Prop) := ∀ a, ∃ b, UnionGraph E b a

def unionSentence : Fml Empty 0 := .all (.ex (Fml.unionGraph 1 0))

theorem eval_unionSentence : unionSentence.eval E Empty.elim Fin.elim0 ↔ HasUnions E := by
  simp [unionSentence, HasUnions, Fml.eval, Fin.snoc]

def Successor (E : M → M → Prop) (a b : M) := ∀ z, E z b ↔ E z a ∨ z = a

theorem successors_exist (hp : HasPairs E) (hu : HasUnions E) (a : M) :
    ∃ b, Successor E a b := by
  obtain ⟨b,hb⟩ := hu (pair hp a (sing hp a))
  refine ⟨b, fun z => ?_⟩
  rw [hb z]
  simp only [pair_mem]
  constructor
  · rintro ⟨v,hv,h⟩
    rcases hv with rfl | rfl
    · exact Or.inl h
    · exact Or.inr ((sing_mem hp a z).1 h)
  · intro h
    rcases h with h | h
    · exact ⟨a,Or.inl rfl,h⟩
    · exact ⟨sing hp a,Or.inr rfl,(sing_mem hp a z).2 h⟩

noncomputable def numerals (hp : HasPairs E) (hu : HasUnions E) (zero : M) : ℕ → M
  | 0 => zero
  | n+1 => Classical.choose (successors_exist hp hu (numerals hp hu zero n))

theorem numeral_succ (hp : HasPairs E) (hu : HasUnions E) (zero : M) (n : ℕ) :
    Successor E (numerals hp hu zero n) (numerals hp hu zero (n+1)) :=
  Classical.choose_spec (successors_exist hp hu _)

theorem numeral_mem (hp : HasPairs E) (hu : HasUnions E) (zero : M) {i j : ℕ}
    (h : i < j) : E (numerals hp hu zero i) (numerals hp hu zero j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    apply (numeral_succ hp hu zero j _).2
    by_cases hij : i = j
    · exact Or.inr (by rw [hij])
    · exact Or.inl (ih (by omega))

theorem numerals_injective (hp : HasPairs E) (hu : HasUnions E) (zero : M)
    (hn : ∀ x, ¬ E x x) : Function.Injective (numerals hp hu zero) := by
  intro i j hij
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (hn _ (hij ▸ numeral_mem hp hu zero h))
  · exact h
  · exact False.elim (hn _ (hij ▸ numeral_mem hp hu zero h))

inductive Fn : ℕ → Type where
  | payload : ℕ → Fn 0
  | label : ℕ → Fn 0
  | down : ℕ → Fn 1

def L : Language where
  Functions := Fn
  Relations := RelationSymbol

def struct (E : M → M → Prop) (P l : ℕ → M) (d : ℕ → M → M) : L.Structure M where
  funMap := fun f => by cases f with
    | payload i => exact fun _ => P i
    | label i => exact fun _ => l i
    | down i => exact fun v => d i (v 0)
  RelMap := fun r => by cases r with | membership => exact fun v => E (v 0) (v 1)

def rel (M : Type) [L.Structure M] (x y : M) : Prop :=
  Structure.RelMap (L := L) RelationSymbol.membership ![x,y]
def payload (M : Type) [L.Structure M] (i : ℕ) : M :=
  Structure.funMap (L := L) (Fn.payload i) Fin.elim0
def label (M : Type) [L.Structure M] (i : ℕ) : M :=
  Structure.funMap (L := L) (Fn.label i) Fin.elim0
def down (M : Type) [L.Structure M] (i : ℕ) (x : M) : M :=
  Structure.funMap (L := L) (Fn.down i) ![x]

abbrev Tm (n : ℕ) := L.Term (Empty ⊕ Fin n)
abbrev BF (n : ℕ) := L.BoundedFormula Empty n
def v {n : ℕ} (i : Fin n) : Tm n := .var (.inr i)
def P {n : ℕ} (i : ℕ) : Tm n := .func (Fn.payload i) Fin.elim0
def tagLevel {n : ℕ} (i : ℕ) : Tm n := .func (Fn.label i) Fin.elim0
def D {n : ℕ} (i : ℕ) (x : Tm n) : Tm n := .func (Fn.down i) ![x]
def mem {n : ℕ} (a b : Tm n) : BF n := .rel RelationSymbol.membership ![a,b]

@[simp] theorem eval_v [L.Structure M] {n} (i : Fin n) (w : Fin n → M) :
    (v i).realize (Sum.elim Empty.elim w) = w i := rfl
@[simp] theorem eval_P [L.Structure M] {n} (i : ℕ) (w : Fin n → M) :
    (P i).realize (Sum.elim Empty.elim w) = payload M i := by
  simp [P, payload]; congr; funext x; exact Fin.elim0 x
@[simp] theorem eval_tagLevel [L.Structure M] {n} (i : ℕ) (w : Fin n → M) :
    (tagLevel i).realize (Sum.elim Empty.elim w) = label M i := by
  simp [tagLevel, label]; congr; funext x; exact Fin.elim0 x
@[simp] theorem eval_D [L.Structure M] {n} (i : ℕ) (x : Tm n) (w : Fin n → M) :
    (D i x).realize (Sum.elim Empty.elim w) = down M i (x.realize (Sum.elim Empty.elim w)) := by
  unfold D down
  rw [Term.realize]
  congr 1
  funext j
  fin_cases j
  rfl
@[simp] theorem eval_mem [L.Structure M] {n} (a b : Tm n) (w : Fin n → M) :
    (mem a b).Realize Empty.elim w ↔
      rel M (a.realize (Sum.elim Empty.elim w)) (b.realize (Sum.elim Empty.elim w)) := by
  change Structure.RelMap (L := L) RelationSymbol.membership _ ↔ _
  have h : (fun i => (![a,b] i).realize (Sum.elim Empty.elim w)) =
      ![a.realize (Sum.elim Empty.elim w),b.realize (Sum.elim Empty.elim w)] := by
    funext i; fin_cases i <;> rfl
  rw [h]; rfl

def atom : Atom ℕ n → Tm n
  | .var i => v i
  | .constant i => P i
def compile : Fml ℕ n → BF n
  | .bot => .falsum
  | .mem a b => mem (atom a) (atom b)
  | .equal a b => .equal (atom a) (atom b)
  | .imp a b => .imp (compile a) (compile b)
  | .all a => .all (compile a)

@[simp] theorem eval_atom [L.Structure M] (a : Atom ℕ n) (w : Fin n → M) :
    (atom a).realize (Sum.elim Empty.elim w) = a.eval (payload M) w := by
  cases a <;> simp [atom, Atom.eval]
theorem eval_compile [L.Structure M] (a : Fml ℕ n) (w : Fin n → M) :
    (compile a).Realize Empty.elim w ↔ a.eval (rel M) (payload M) w := by
  induction a with
  | bot => rfl
  | mem a b => simp [compile, Fml.eval]
  | equal a b => simp [compile, Fml.eval, BoundedFormula.Realize]
  | imp a b ha hb => simp [compile, Fml.eval, ha, hb]
  | all a ha => simp [compile, Fml.eval, ha]

theorem sentence_eval [L.Structure M] (a : BF 0) :
    M ⊨ a ↔ a.Realize (Empty.elim : Empty → M) Fin.elim0 := by
  rw [Sentence.Realize, Formula.Realize]
  have h : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  have h2 : (default : Fin 0 → M) = Fin.elim0 := Subsingleton.elim _ _
  rw [h,h2]

def shiftAx (i : ℕ) : BF 0 :=
  .all ((mem (v 0) (P i)).iff (mem (D i (v 0)) (P (i+1))))
def injectAx (i : ℕ) : BF 0 :=
  .all (.all (.imp (.equal (D i (v 0)) (D i (v 1))) (.equal (v 0) (v 1))))
def surjectAx (i : ℕ) : BF 0 :=
  .all (.ex (.equal (D i (v 1)) (v 0)))
def coherentAx (i : ℕ) : BF 0 :=
  .all (.all ((mem (v 0) (v 1)).iff (mem (D (i+1) (v 0)) (D i (v 1)))))
def successorAx (i : ℕ) : BF 0 :=
  .all ((mem (v 0) (tagLevel i)).iff
    ((mem (v 0) (tagLevel (i+1))) ⊔ (.equal (v 0) (tagLevel (i+1)))))
def distinctAx (i j : ℕ) : BF 0 := (BoundedFormula.equal (tagLevel i : Tm 0) (tagLevel j)).not

@[simp] theorem eval_shiftAx [L.Structure M] (i : ℕ) :
    M ⊨ shiftAx i ↔ ∀ x, rel M x (payload M i) ↔ rel M (down M i x) (payload M (i+1)) := by
  simp [sentence_eval, shiftAx, BoundedFormula.realize_all, BoundedFormula.realize_iff, Fin.snoc]
@[simp] theorem eval_injectAx [L.Structure M] (i : ℕ) :
    M ⊨ injectAx i ↔ Function.Injective (down M i) := by
  simp [sentence_eval, injectAx, BoundedFormula.Realize, Function.Injective, Fin.snoc]
@[simp] theorem eval_surjectAx [L.Structure M] (i : ℕ) :
    M ⊨ surjectAx i ↔ Function.Surjective (down M i) := by
  simp [sentence_eval, surjectAx, BoundedFormula.Realize, Fin.snoc, Function.Surjective]
@[simp] theorem eval_coherentAx [L.Structure M] (i : ℕ) :
    M ⊨ coherentAx i ↔ ∀ x y, rel M x y ↔ rel M (down M (i+1) x) (down M i y) := by
  simp [sentence_eval, coherentAx, BoundedFormula.realize_all, BoundedFormula.realize_iff, Fin.snoc]
@[simp] theorem eval_successorAx [L.Structure M] (i : ℕ) :
    M ⊨ successorAx i ↔ Successor (rel M) (label M (i+1)) (label M i) := by
  simp [sentence_eval, successorAx, BoundedFormula.realize_iff, BoundedFormula.Realize, Successor, Fin.snoc]
  classical
  apply forall_congr'
  intro z
  tauto
@[simp] theorem eval_distinctAx [L.Structure M] (i j : ℕ) :
    M ⊨ distinctAx i j ↔ label M i ≠ label M j := by
  simp [sentence_eval, distinctAx, BoundedFormula.Realize]


inductive Axiom (S : Set (Fml Empty 0)) : BF 0 → Prop where
  | ambient {φ} : φ ∈ S → Axiom S (compile φ.embed)
  | tower (i : ℕ) : Axiom S (compile (towerSentence i))
  | shift (i : ℕ) : Axiom S (shiftAx i)
  | inject (i : ℕ) : Axiom S (injectAx i)
  | surject (i : ℕ) : Axiom S (surjectAx i)
  | coherent (i : ℕ) : Axiom S (coherentAx i)
  | successor (i : ℕ) : Axiom S (successorAx i)
  | distinct (i j : ℕ) : i ≠ j → Axiom S (distinctAx i j)

def Theory (S : Set (Fml Empty 0)) : L.Theory := {φ | Axiom S φ}

noncomputable def finiteStructure (C : ShiftedPowers E) (hp : HasPairs E)
    (hu : HasUnions E) (zero : M) (N : ℕ) : L.Structure M :=
  struct E (fun i => C.B (N-i)) (fun i => numerals hp hu zero (N-i))
    (fun i => (C.f (N-(i+1))).symm)

theorem finite_axiom (S : Set (Fml Empty 0)) (hS : ∀ φ ∈ S, φ.eval E Empty.elim Fin.elim0)
    (C : ShiftedPowers E) (hp : HasPairs E) (hu : HasUnions E) (zero : M)
    (hn : ∀ x, ¬ E x x) {φ : BF 0} (hφ : Axiom S φ) :
    ∃ K : ℕ, ∀ N ≥ K, @Sentence.Realize L M (finiteStructure C hp hu zero N) φ := by
  cases hφ with
  | ambient h =>
    refine ⟨0, fun N _ => ?_⟩
    letI := finiteStructure C hp hu zero N
    change M ⊨ compile _
    rw [sentence_eval, eval_compile]
    simpa [rel,payload,finiteStructure,struct] using hS _ h
  | tower i =>
    refine ⟨i+1, fun N hN => ?_⟩
    letI := finiteStructure C hp hu zero N
    change M ⊨ compile (towerSentence i)
    rw [sentence_eval, eval_compile, eval_towerSentence]
    change IsPowerSet E (C.B (N-i)) (C.B (N-(i+1)))
    have h : N-(i+1)+1 = N-i := by omega
    rw [← h]
    exact C.power _
  | shift i =>
    refine ⟨i+1, fun N hN => ?_⟩
    letI := finiteStructure C hp hu zero N
    change M ⊨ shiftAx i
    rw [eval_shiftAx]
    intro x
    change E x (C.B (N-i)) ↔ E ((C.f (N-(i+1))).symm x) (C.B (N-(i+1)))
    have h : N-(i+1)+1 = N-i := by omega
    have hc := C.mem (N-(i+1)) ((C.f (N-(i+1))).symm x) (C.B (N-(i+1)))
    rw [Equiv.apply_symm_apply, C.shift, h] at hc
    exact hc.symm
  | inject i =>
    refine ⟨0, fun N _ => ?_⟩
    letI := finiteStructure C hp hu zero N
    change M ⊨ injectAx i
    rw [eval_injectAx]
    exact (C.f _).symm.injective
  | surject i =>
    refine ⟨0, fun N _ => ?_⟩
    letI := finiteStructure C hp hu zero N
    change M ⊨ surjectAx i
    rw [eval_surjectAx]
    exact (C.f _).symm.surjective
  | coherent i =>
    refine ⟨i+2, fun N hN => ?_⟩
    letI := finiteStructure C hp hu zero N
    change M ⊨ coherentAx i
    rw [eval_coherentAx]
    intro x y
    change E x y ↔ E ((C.f (N-(i+1+1))).symm x) ((C.f (N-(i+1))).symm y)
    have h : N-(i+1+1)+1 = N-(i+1) := by omega
    have hc := C.mem (N-(i+1+1)) ((C.f (N-(i+1+1))).symm x) ((C.f (N-(i+1))).symm y)
    rw [h, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hc
    exact hc.symm
  | successor i =>
    refine ⟨i+1, fun N hN => ?_⟩
    letI := finiteStructure C hp hu zero N
    change M ⊨ successorAx i
    rw [eval_successorAx]
    change Successor E (numerals hp hu zero (N-(i+1))) (numerals hp hu zero (N-i))
    have h : N-(i+1)+1 = N-i := by omega
    rw [← h]
    exact numeral_succ hp hu zero _
  | distinct i j hij =>
    refine ⟨max i j, fun N hN => ?_⟩
    letI := finiteStructure C hp hu zero N
    change M ⊨ distinctAx i j
    rw [eval_distinctAx]
    change numerals hp hu zero (N-i) ≠ numerals hp hu zero (N-j)
    intro h
    have hh := numerals_injective hp hu zero hn h
    omega

theorem compactness (S : Set (Fml Empty 0)) [Nonempty M]
    (hS : ∀ φ ∈ S, φ.eval E Empty.elim Fin.elim0)
    (C : ShiftedPowers E) (hp : HasPairs E) (hu : HasUnions E) (zero : M)
    (hn : ∀ x, ¬ E x x) : (Theory S).IsSatisfiable := by
  apply FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable.2
  intro Δ hΔ
  obtain ⟨N, hN⟩ := finite_uniform_bound Δ
    (fun φ N => @Sentence.Realize L M (finiteStructure C hp hu zero N) φ)
    (fun φ hφ => finite_axiom S hS C hp hu zero hn (hΔ hφ))
  letI := finiteStructure C hp hu zero N
  haveI : M ⊨ (Δ : L.Theory) := ⟨fun φ hφ => hN N le_rfl φ hφ⟩
  exact FirstOrder.Language.Theory.Model.isSatisfiable M

/-- The ambient model and actual internal tagged sets. F is one external
total function of the carrier, with bijective restrictions on the tiers.
No internal graph of F and no expanded Separation are required. -/
structure Hierarchy (E : M → M → Prop) where
  hp : HasPairs E
  P : ℕ → M
  level : ℕ → M
  B : ℕ → M
  power : ∀ i, IsPowerSet E (P i) (P (i+1))
  successor : ∀ i, Successor E (level (i+1)) (level i)
  distinct : Function.Injective level
  tagged : ∀ i z, E z (B i) ↔ ∃ p, E p (P i) ∧ z = ordered hp p (level i)
  F : M → M
  down : ℕ → M → M
  down_bijective : ∀ i, Function.Bijective (down i)
  down_tier : ∀ i x, E x (P i) ↔ E (down i x) (P (i+1))
  down_coherent : ∀ i x y, E x y ↔ E (down (i+1) x) (down i y)
  F_spec : ∀ i p, E p (P i) →
    F (ordered hp p (level i)) = ordered hp (down i p) (level (i+1))

namespace Hierarchy
variable (H : Hierarchy E)

theorem tag_inj {p q : M} {i j : ℕ}
    (h : ordered H.hp p (H.level i) = ordered H.hp q (H.level j)) : p = q ∧ i = j := by
  have hh := ordered_injective H.hp (a₁ := (p,H.level i)) (a₂ := (q,H.level j)) h
  exact ⟨congrArg Prod.fst hh,H.distinct (congrArg Prod.snd hh)⟩

def TaggedMem (x y : M) : Prop :=
  ∃ p q l k, x = ordered H.hp q l ∧ y = ordered H.hp p k ∧ Successor E l k ∧ E q p

theorem taggedMem_iff (i : ℕ) (q p : M) :
    H.TaggedMem (ordered H.hp q (H.level (i+1))) (ordered H.hp p (H.level i)) ↔ E q p := by
  constructor
  · rintro ⟨p',q',l,k,hq,hp,_,hm⟩
    have hq' := congrArg Prod.fst (ordered_injective H.hp (a₁ := (q,H.level (i+1))) (a₂ := (q',l)) hq)
    have hp' := congrArg Prod.fst (ordered_injective H.hp (a₁ := (p,H.level i)) (a₂ := (p',k)) hp)
    change q = q' at hq'
    change p = p' at hp'
    rw [hq', hp']
    exact hm
  · intro h
    exact ⟨p,q,_,_,rfl,rfl,H.successor i,h⟩

theorem F_range (i : ℕ) (x : M) (hx : E x (H.B i)) : E (H.F x) (H.B (i+1)) := by
  obtain ⟨p,hp,rfl⟩ := (H.tagged i x).1 hx
  rw [H.F_spec i p hp]
  exact (H.tagged _ _).2 ⟨_,(H.down_tier i p).1 hp,rfl⟩

theorem F_inj (i : ℕ) (x y : M) (hx : E x (H.B i)) (hy : E y (H.B i))
    (h : H.F x = H.F y) : x = y := by
  obtain ⟨p,hp,rfl⟩ := (H.tagged i x).1 hx
  obtain ⟨q,hq,rfl⟩ := (H.tagged i y).1 hy
  rw [H.F_spec i p hp,H.F_spec i q hq] at h
  rw [(H.down_bijective i).1 (H.tag_inj h).1]

theorem F_surj (i : ℕ) (y : M) (hy : E y (H.B (i+1))) :
    ∃ x, E x (H.B i) ∧ H.F x = y := by
  obtain ⟨q,hq,rfl⟩ := (H.tagged (i+1) y).1 hy
  obtain ⟨p,rfl⟩ := (H.down_bijective i).2 q
  have hp := (H.down_tier i p).2 hq
  exact ⟨_,(H.tagged _ _).2 ⟨p,hp,rfl⟩,H.F_spec i p hp⟩

theorem F_coherent (i : ℕ) (x y : M) (hx : E x (H.B (i+1))) (hy : E y (H.B i)) :
    H.TaggedMem x y ↔ H.TaggedMem (H.F x) (H.F y) := by
  obtain ⟨q,hq,rfl⟩ := (H.tagged (i+1) x).1 hx
  obtain ⟨p,hp,rfl⟩ := (H.tagged i y).1 hy
  rw [H.F_spec _ q hq,H.F_spec _ p hp,H.taggedMem_iff,H.taggedMem_iff]
  exact H.down_coherent i q p

theorem tier_extensional (he : Extensional E) (i : ℕ) (x y : M)
    (hx : E x (H.B i)) (hy : E y (H.B i))
    (h : ∀ z, E z (H.B (i+1)) → (H.TaggedMem z x ↔ H.TaggedMem z y)) : x = y := by
  obtain ⟨p,hp,rfl⟩ := (H.tagged i x).1 hx
  obtain ⟨q,hq,rfl⟩ := (H.tagged i y).1 hy
  suffices p = q by rw [this]
  apply he
  intro z
  constructor
  · intro hz
    have hz' := (H.power i p).1 hp z hz
    have hh := h (ordered H.hp z (H.level (i+1))) ((H.tagged _ _).2 ⟨z,hz',rfl⟩)
    rw [H.taggedMem_iff,H.taggedMem_iff] at hh
    exact hh.1 hz
  · intro hz
    have hz' := (H.power i q).1 hq z hz
    have hh := h (ordered H.hp z (H.level (i+1))) ((H.tagged _ _).2 ⟨z,hz',rfl⟩)
    rw [H.taggedMem_iff,H.taggedMem_iff] at hh
    exact hh.2 hz
end Hierarchy

/-- Glue the maps after compactness, using the distinct level labels.
The external F is given identity values off the union of the tagged tiers. -/
noncomputable def assembleF (hp : HasPairs E) (P level : ℕ → M)
    (d : ℕ → M → M) (x : M) : M := by
  classical
  exact if h : ∃ ip : ℕ × M, E ip.2 (P ip.1) ∧ x = ordered hp ip.2 (level ip.1) then
    let ip := Classical.choose h
    ordered hp (d ip.1 ip.2) (level (ip.1+1))
  else x

theorem assembleF_spec (hp : HasPairs E) (P level : ℕ → M)
    (d : ℕ → M → M) (hl : Function.Injective level) (i : ℕ) (p : M) (h : E p (P i)) :
    assembleF hp P level d (ordered hp p (level i)) = ordered hp (d i p) (level (i+1)) := by
  classical
  unfold assembleF
  let hex : ∃ ip : ℕ × M, E ip.2 (P ip.1) ∧ ordered hp p (level i) = ordered hp ip.2 (level ip.1) :=
    ⟨(i,p),h,rfl⟩
  rw [dif_pos hex]
  have hh := (Classical.choose_spec hex).2
  have hh' := ordered_injective hp (a₁ := (p,level i))
    (a₂ := ((Classical.choose hex).2,level (Classical.choose hex).1)) hh
  have h₁ := hl (congrArg Prod.snd hh')
  have h₂ : p = (Classical.choose hex).2 := congrArg Prod.fst hh'
  change ordered hp (d (Classical.choose hex).1 (Classical.choose hex).2) _ = _
  rw [← h₁,← h₂]

theorem tag_sets (hp : HasPairs E) (he : Extensional E) (hr : ParamReplacement E)
    (P level : ℕ → M) : ∃ B : ℕ → M, ∀ i z, E z (B i) ↔
        ∃ p, E p (P i) ∧ z = ordered hp p (level i) := by
  have h (i : ℕ) : DefMap E (fun p => ordered hp p (level i)) :=
    def_ordered hp he (.var 0) (.constant (level i)) (.var 1)
  choose B hB using fun i => image_exists hr (h i) (P i)
  exact ⟨B,fun i z => (hB i z).trans (exists_congr fun p => and_congr_right fun _ => eq_comm)⟩

def HierarchySatisfiable (S : Set (Fml Empty 0)) : Prop :=
  ∃ (M : Type) (_ : Nonempty M) (E : M → M → Prop),
    (∀ φ ∈ S, φ.eval E Empty.elim Fin.elim0) ∧ Nonempty (Hierarchy E)

theorem model_to_tagged (S : Set (Fml Empty 0)) (hZF : SourceAxioms S)
    (h : (Theory S).IsSatisfiable) : HierarchySatisfiable S := by
  obtain ⟨M⟩ := h
  let E := rel M
  let P := payload M
  let l := label M
  let d := down M
  have hreal {φ : BF 0} (ha : Axiom S φ) : M ⊨ φ :=
    FirstOrder.Language.Theory.realize_sentence_of_mem (Theory S) ha
  have hS : ∀ φ ∈ S, φ.eval E Empty.elim Fin.elim0 := by
    intro φ hφ
    have hh := hreal (Axiom.ambient hφ)
    rw [sentence_eval,eval_compile] at hh
    simpa [E] using hh
  have he : Extensional E := by
    simpa [extensionalitySentence,Fml.eval,Atom.eval,Fin.snoc,Extensional] using hS _ hZF.1
  let hp := (eval_pairingSentence (E := E)).1 (hS _ hZF.2.2.1)
  have hr := paramReplacement_of_pure (pureReplacement_of_axioms S hZF.2.2.2.2 hS)
  obtain ⟨B,hB⟩ := tag_sets hp he hr P l
  have hl : Function.Injective l := by
    intro i j
    by_contra! hij
    exact (eval_distinctAx i j).1 (hreal (.distinct i j hij.2)) hij.1
  refine ⟨M,inferInstance,E,hS,⟨⟨hp,P,l,B,?_,?_,hl,hB,assembleF hp P l d,d,?_,?_,?_,?_⟩⟩⟩
  · intro i
    have hh := hreal (.tower i)
    rw [sentence_eval,eval_compile,eval_towerSentence] at hh
    exact hh
  · exact fun i => (eval_successorAx i).1 (hreal (.successor i))
  · exact fun i => ⟨(eval_injectAx i).1 (hreal (.inject i)),(eval_surjectAx i).1 (hreal (.surject i))⟩
  · exact fun i => (eval_shiftAx i).1 (hreal (.shift i))
  · exact fun i => (eval_coherentAx i).1 (hreal (.coherent i))
  · exact assembleF_spec hp P l d hl

/-- The main relative consistency theorem in model-existence form. -/
theorem boffa_to_coherent_tagged (S : Set (Fml Empty 0)) (cmp : Fml Empty 2)
    (hZF : SourceAxioms S) (hU : unionSentence ∈ S) (h0 : emptySentence ∈ S)
    (h : BoffaSatisfiableWithRank S cmp) : HierarchySatisfiable S := by
  obtain ⟨M,hne,E,hS,hpair,j,hj,hshift⟩ := h
  letI := hne
  have he : Extensional E := by
    simpa [extensionalitySentence,Fml.eval,Atom.eval,Fin.snoc,Extensional] using hS _ hZF.1
  have hr := paramReplacement_of_pure (pureReplacement_of_axioms S hZF.2.2.2.2 hS)
  have hn := no_self_of_foundation hpair (hS _ hZF.2.2.2.1)
  obtain ⟨D⟩ := scott_shift_to_data ((eval_powerSetSentence E).1 (hS _ hZF.2.1))
    he hpair hr hn j hj _ hshift
  obtain ⟨zero,_⟩ := (eval_emptySentence E).1 (hS _ h0)
  exact model_to_tagged S hZF (compactness S hS (D.toShiftedPowers he) hpair
    ((eval_unionSentence (E := E)).1 (hS _ hU)) zero hn)

end CoherentTagged
end StrictHomogeneity

#print axioms StrictHomogeneity.CoherentTagged.boffa_to_coherent_tagged
#print axioms StrictHomogeneity.CoherentTagged.Hierarchy.F_coherent
#print axioms StrictHomogeneity.CoherentTagged.Hierarchy.tier_extensional

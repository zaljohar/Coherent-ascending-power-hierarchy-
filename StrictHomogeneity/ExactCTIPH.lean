import StrictHomogeneity.ExactZF

namespace StrictHomogeneity
open FirstOrder Language DefinableMaps CoherentTagged
namespace ExactFO

/-- Target constants are exactly P_i, B_i and ell_i. The source instead
uses Empty for the constant type, so it has no constant symbols. -/
inductive Name where
  | payload : ℕ → Name
  | tagged : ℕ → Name
  | label : ℕ → Name

inductive Fn (C : Type) : ℕ → Type where
  | named : C → Fn C 0
  | shift : Fn C 1

def lang (C : Type) : Language where
  Functions := Fn C
  Relations := RelationSymbol

variable {C M : Type}

def structureOn (E : M → M → Prop) (A : C → M) (f : M → M) : (lang C).Structure M where
  funMap := fun s => by cases s with
    | named c => exact fun _ => A c
    | shift => exact fun v => f (v 0)
  RelMap := fun r => by cases r with | membership => exact fun v => E (v 0) (v 1)

abbrev Tm (C : Type) (n : ℕ) := (lang C).Term (Empty ⊕ Fin n)
abbrev BF (C : Type) (n : ℕ) := (lang C).BoundedFormula Empty n

def rel (M : Type) [ (lang C).Structure M] (x y : M) : Prop :=
  Structure.RelMap (L := lang C) RelationSymbol.membership ![x,y]
def name (M : Type) [(lang C).Structure M] (c : C) : M :=
  Structure.funMap (L := lang C) (Fn.named c) Fin.elim0
def shift (M : Type) [(lang C).Structure M] (x : M) : M :=
  Structure.funMap (L := lang C) Fn.shift ![x]

def v {n : ℕ} (i : Fin n) : Tm C n := .var (.inr i)
def c {n : ℕ} (a : C) : Tm C n := .func (Fn.named a) Fin.elim0
def f {n : ℕ} (x : Tm C n) : Tm C n := .func Fn.shift ![x]
def mem {n : ℕ} (a b : Tm C n) : BF C n := .rel RelationSymbol.membership ![a,b]
def eq {n : ℕ} (a b : Tm C n) : BF C n := .equal a b

def wk {n : ℕ} (t : Tm C n) : Tm C (n+1) :=
  t.relabel (Sum.map id Fin.castSucc)

def val [(lang C).Structure M] {n} (t : Tm C n) (w : Fin n → M) : M :=
  t.realize (Sum.elim Empty.elim w)
def sat [(lang C).Structure M] {n} (φ : BF C n) (w : Fin n → M) : Prop :=
  φ.Realize Empty.elim w

@[simp] theorem val_v [(lang C).Structure M] {n} (i : Fin n) (w : Fin n → M) :
    val (v (C := C) i) w = w i := rfl
@[simp] theorem val_c [(lang C).Structure M] {n} (a : C) (w : Fin n → M) :
    val (c a) w = name M a := by
  simp [val,c,name]
  congr; funext i; exact Fin.elim0 i
@[simp] theorem val_f [(lang C).Structure M] {n} (x : Tm C n) (w : Fin n → M) :
    val (f x) w = shift (C := C) M (val x w) := by
  unfold val f shift
  rw [Term.realize]
  congr 1
  funext j
  fin_cases j
  rfl
@[simp] theorem val_wk [(lang C).Structure M] {n} (t : Tm C n) (w : Fin n → M) (a : M) :
    val (wk t) (Fin.snoc w a) = val t w := by
  unfold val wk
  rw [Term.realize_relabel]
  congr 1
  funext i
  cases i with
  | inl e => exact e.elim
  | inr i => simp [Function.comp_def]
@[simp] theorem sat_mem [(lang C).Structure M] {n} (a b : Tm C n) (w : Fin n → M) :
    sat (mem a b) w ↔ rel (C := C) M (val a w) (val b w) := by
  change Structure.RelMap (L := lang C) RelationSymbol.membership _ ↔ _
  have h : (fun i => (![a,b] i).realize (Sum.elim Empty.elim w)) = ![val a w,val b w] := by
    funext i; fin_cases i <;> rfl
  rw [h]; rfl
@[simp] theorem sat_eq [(lang C).Structure M] {n} (a b : Tm C n) (w : Fin n → M) :
    sat (eq a b) w ↔ val a w = val b w := Iff.rfl
@[simp] theorem sat_all [(lang C).Structure M] {n} (a : BF C (n+1)) (w : Fin n → M) :
    sat a.all w ↔ ∀ x, sat a (Fin.snoc w x) := Iff.rfl
@[simp] theorem sat_ex [(lang C).Structure M] {n} (a : BF C (n+1)) (w : Fin n → M) :
    sat a.ex w ↔ ∃ x, sat a (Fin.snoc w x) := BoundedFormula.realize_ex
@[simp] theorem sat_inf [(lang C).Structure M] {n} (a b : BF C n) (w : Fin n → M) :
    sat (a ⊓ b) w ↔ sat a w ∧ sat b w := BoundedFormula.realize_inf
@[simp] theorem sat_sup [(lang C).Structure M] {n} (a b : BF C n) (w : Fin n → M) :
    sat (a ⊔ b) w ↔ sat a w ∨ sat b w := BoundedFormula.realize_sup
@[simp] theorem sat_imp [(lang C).Structure M] {n} (a b : BF C n) (w : Fin n → M) :
    sat (a.imp b) w ↔ (sat a w → sat b w) := Iff.rfl
@[simp] theorem sat_iff [(lang C).Structure M] {n} (a b : BF C n) (w : Fin n → M) :
    sat (a.iff b) w ↔ (sat a w ↔ sat b w) := BoundedFormula.realize_iff
@[simp] theorem sat_not [(lang C).Structure M] {n} (a : BF C n) (w : Fin n → M) :
    sat a.not w ↔ ¬ sat a w := Iff.rfl

theorem sentence_eval [(lang C).Structure M] (a : BF C 0) :
    M ⊨ a ↔ sat a (Fin.elim0 : Fin 0 → M) := by
  rw [Sentence.Realize, Formula.Realize]
  have h : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  have h2 : (default : Fin 0 → M) = Fin.elim0 := Subsingleton.elim _ _
  rw [h,h2]
  rfl

def atom {n m : ℕ} (s : Fin n → Tm C m) : Atom Empty n → Tm C m
  | .var i => s i
  | .constant e => e.elim

def extend {n m : ℕ} (s : Fin n → Tm C m) : Fin (n+1) → Tm C (m+1) :=
  Fin.lastCases (v (Fin.last m)) (fun i => wk (s i))

/-- Compile a pure formula, substituting arbitrary terms for free variables.
All binders are lifted capture-free. -/
def compileAt : {n m : ℕ} → Fml Empty n → (Fin n → Tm C m) → BF C m
  | _,_,.bot,_ => .falsum
  | _,_,.equal a b,s => eq (atom s a) (atom s b)
  | _,_,.mem a b,s => mem (atom s a) (atom s b)
  | _,_,.imp a b,s => .imp (compileAt a s) (compileAt b s)
  | _,_,.all a,s => .all (compileAt a (extend s))

theorem val_atom [(lang C).Structure M] {n m} (a : Atom Empty n)
    (s : Fin n → Tm C m) (w : Fin m → M) :
    val (atom s a) w = a.eval Empty.elim (fun i => val (s i) w) := by
  cases a with
  | var => rfl
  | constant e => exact e.elim

theorem eval_compileAt [(lang C).Structure M] {n m} (a : Fml Empty n)
    (s : Fin n → Tm C m) (w : Fin m → M) :
    sat (compileAt a s) w ↔ a.eval (rel (C := C) M) Empty.elim (fun i => val (s i) w) := by
  induction a generalizing m with
  | bot => rfl
  | equal a b => simp [compileAt,Fml.eval,val_atom]
  | mem a b => simp [compileAt,Fml.eval,val_atom]
  | imp a b ha hb => simp [compileAt,Fml.eval,ha,hb]
  | all a ha =>
    simp only [compileAt,sat_all,Fml.eval,ha]
    apply forall_congr'
    intro x
    have h : (fun i => val (extend s i) (Fin.snoc w x)) =
        Fin.snoc (fun i => val (s i) w) x := by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [extend]
    rw [h]

def pure (φ : Fml Empty 0) : BF C 0 := compileAt φ Fin.elim0
theorem eval_pure [(lang C).Structure M] (φ : Fml Empty 0) :
    M ⊨ (pure (C := C) φ) ↔ φ.eval (rel (C := C) M) Empty.elim Fin.elim0 := by
  rw [sentence_eval,pure,eval_compileAt]
  have h : (fun i : Fin 0 => val (Fin.elim0 i : Tm C 0) (Fin.elim0 : Fin 0 → M)) = Fin.elim0 := Subsingleton.elim _ _
  rw [h]

def subFO {n} (a b : Tm C n) : BF C n :=
  .all (.imp (mem (v (Fin.last n)) (wk a)) (mem (v (Fin.last n)) (wk b)))
def successorFO {n} (a b : Tm C n) : BF C n :=
  .all ((mem (v (Fin.last n)) (wk b)).iff
    (mem (v (Fin.last n)) (wk a) ⊔ eq (v (Fin.last n)) (wk a)))
def pairFO {n} (out a b : Tm C n) : BF C n :=
  .all ((mem (v (Fin.last n)) (wk out)).iff
    (eq (v (Fin.last n)) (wk a) ⊔ eq (v (Fin.last n)) (wk b)))
def orderedFO {n} (out a b : Tm C n) : BF C n :=
  .ex (.ex (pairFO (v (Fin.last n).castSucc) (wk (wk a)) (wk (wk a)) ⊓
    (pairFO (v (Fin.last (n+1))) (wk (wk a)) (wk (wk b)) ⊓
      pairFO (wk (wk out)) (v (Fin.last n).castSucc) (v (Fin.last (n+1))))))

@[simp] theorem sat_subFO [(lang C).Structure M] {n} (a b : Tm C n) (w : Fin n → M) :
    sat (subFO a b) w ↔ ∀ x, rel (C := C) M x (val a w) → rel (C := C) M x (val b w) := by
  simp [subFO]
@[simp] theorem sat_successorFO [(lang C).Structure M] {n} (a b : Tm C n) (w : Fin n → M) :
    sat (successorFO a b) w ↔ Successor (rel (C := C) M) (val a w) (val b w) := by
  simp [successorFO,Successor]
@[simp] theorem sat_pairFO [(lang C).Structure M] {n} (o a b : Tm C n) (w : Fin n → M) :
    sat (pairFO o a b) w ↔ ∀ x, rel (C := C) M x (val o w) ↔ x = val a w ∨ x = val b w := by
  simp [pairFO]

theorem sat_orderedFO [(lang C).Structure M] (hp : HasPairs (rel (C := C) M))
    (he : Extensional (rel (C := C) M)) {n} (o a b : Tm C n) (w : Fin n → M) :
    sat (orderedFO o a b) w ↔ val o w = ordered hp (val a w) (val b w) := by
  simp only [orderedFO,sat_ex,sat_inf,sat_pairFO,val_wk,val_v,Fin.snoc_last,Fin.snoc_castSucc]
  constructor
  · rintro ⟨s,t,hs,ht,ho⟩
    have hs' : s = sing hp (val a w) := he _ _ (fun x => (hs x).trans (by simp [sing_mem]))
    have ht' : t = pair hp (val a w) (val b w) := he _ _ (fun x => (ht x).trans (pair_mem hp _ _ _).symm)
    subst s t
    exact he _ _ (fun x => (ho x).trans (pair_mem hp _ _ _).symm)
  · intro h
    refine ⟨sing hp (val a w),pair hp (val a w) (val b w),?_,pair_mem hp _ _,?_⟩
    · intro x; simp [sing_mem]
    · rw [h]; exact pair_mem hp _ _

def taggedMemFO {n} (x y : Tm C n) : BF C n :=
  .ex (.ex (.ex (.ex
    (orderedFO (wk (wk (wk (wk x)))) (v (Fin.last (n+1)).castSucc.castSucc)
      (v (Fin.last (n+2)).castSucc) ⊓
    (orderedFO (wk (wk (wk (wk y)))) (v (Fin.last n).castSucc.castSucc.castSucc)
      (v (Fin.last (n+3))) ⊓
    (successorFO (v (Fin.last (n+2)).castSucc) (v (Fin.last (n+3))) ⊓
     mem (v (Fin.last (n+1)).castSucc.castSucc) (v (Fin.last n).castSucc.castSucc.castSucc)))))))

theorem sat_taggedMemFO [(lang C).Structure M] (hp : HasPairs (rel (C := C) M))
    (he : Extensional (rel (C := C) M)) {n} (x y : Tm C n) (w : Fin n → M) :
    sat (taggedMemFO x y) w ↔
      ∃ p q l k, val x w = ordered hp q l ∧ val y w = ordered hp p k ∧
        Successor (rel (C := C) M) l k ∧ rel (C := C) M q p := by
  simp [taggedMemFO,sat_orderedFO hp he]


namespace Target

abbrev L := lang Name
abbrev T (n : ℕ) := Tm Name n
abbrev A (n : ℕ) := BF Name n
def P {n} (i : ℕ) : T n := c (.payload i)
def B {n} (i : ℕ) : T n := c (.tagged i)
def ell {n} (i : ℕ) : T n := c (.label i)

def powerAx (i : ℕ) : A 0 := .all ((mem (v 0) (P i)).iff (subFO (v 0) (P (i+1))))
def labelAx (i : ℕ) : A 0 := successorFO (ell (i+1)) (ell i)
def distinctAx (i j : ℕ) : A 0 := (eq (ell i) (ell j)).not
def taggedAx (i : ℕ) : A 0 := .all ((mem (v 0) (B i)).iff
  (.ex (mem (v 1) (P i) ⊓ orderedFO (v 0) (v 1) (ell i))))
def rangeAx (i : ℕ) : A 0 := .all (.imp (mem (v 0) (B i)) (mem (f (v 0)) (B (i+1))))
def injectAx (i : ℕ) : A 0 := .all (.all (.imp
  (mem (v 0) (B i) ⊓ (mem (v 1) (B i) ⊓ eq (f (v 0)) (f (v 1)))) (eq (v 0) (v 1))))
def surjectAx (i : ℕ) : A 0 := .all (.imp (mem (v 0) (B (i+1)))
  (.ex (mem (v 1) (B i) ⊓ eq (f (v 1)) (v 0))))
def coherenceAx (i : ℕ) : A 0 := .all (.all (.imp
  (mem (v 0) (B (i+1)) ⊓ mem (v 1) (B i))
  ((taggedMemFO (v 0) (v 1)).iff (taggedMemFO (f (v 0)) (f (v 1))))))

/-- Axioms 1–9, exactly as pure ZF, and the eight specified indexed
numbered groups 10–17. Only one unary function symbol occurs. -/
inductive Axiom : A 0 → Prop where
  | ambient {φ} : φ ∈ ExactZF.ZF → Axiom (pure φ)
  | power (i : ℕ) : Axiom (powerAx i)
  | label (i : ℕ) : Axiom (labelAx i)
  | distinct (i j : ℕ) : i ≠ j → Axiom (distinctAx i j)
  | tagged (i : ℕ) : Axiom (taggedAx i)
  | range (i : ℕ) : Axiom (rangeAx i)
  | inject (i : ℕ) : Axiom (injectAx i)
  | surject (i : ℕ) : Axiom (surjectAx i)
  | coherence (i : ℕ) : Axiom (coherenceAx i)

def CTIPH : L.Theory := {φ | Axiom φ}

def names {E : M → M → Prop} (H : SingleF E) : Name → M
  | .payload i => H.P i
  | .tagged i => H.B i
  | .label i => H.level i

theorem axiom_realized {E : M → M → Prop} (H : SingleF E)
    (he : Extensional E) (hS : ∀ φ ∈ ExactZF.ZF, φ.eval E Empty.elim Fin.elim0)
    {σ : A 0} (hσ : Axiom σ) :
    @Sentence.Realize L M (structureOn E (names H) H.F) σ := by
  letI := structureOn E (names H) H.F
  change M ⊨ σ
  have hrel : rel (C := Name) M = E := rfl
  have hname : name M = names H := rfl
  have hf : shift (C := Name) M = H.F := rfl
  have hp' : HasPairs (rel (C := Name) M) := H.hp
  have he' : Extensional (rel (C := Name) M) := he
  cases hσ with
  | ambient h =>
    rw [eval_pure,hrel]
    exact hS _ h
  | power i =>
    rw [sentence_eval]
    simp [powerAx,P,hrel,hname,names,IsPowerSet]
    exact H.power i
  | label i =>
    rw [sentence_eval]
    simp [labelAx,ell,hrel,hname,names]
    exact H.successor i
  | distinct i j h =>
    rw [sentence_eval]
    simp [distinctAx,ell,hname,names]
    exact fun h' => h (H.distinct h')
  | tagged i =>
    rw [sentence_eval]
    simp [taggedAx,B,P,ell,sat_orderedFO hp' he',hrel,hname,names]
    exact H.tagged i
  | range i =>
    rw [sentence_eval]
    simp [rangeAx,B,hrel,hname,names,hf]
    exact H.range i
  | inject i =>
    rw [sentence_eval]
    simp [injectAx,B,hrel,hname,names,hf,Fin.snoc]
    intro x y hx hy hxy
    exact H.injective i x y hx hy hxy
  | surject i =>
    rw [sentence_eval]
    simp [surjectAx,B,hrel,hname,names,hf]
    exact H.surjective i
  | coherence i =>
    rw [sentence_eval]
    simp [coherenceAx,B,sat_taggedMemFO hp' he',hrel,hname,names,hf,Fin.snoc]
    intro x y hx hy
    simpa using H.coherent i x y hx hy

theorem singleF_model {E : M → M → Prop} [Nonempty M] (H : SingleF E)
    (he : Extensional E) (hS : ∀ φ ∈ ExactZF.ZF, φ.eval E Empty.elim Fin.elim0) :
    CTIPH.IsSatisfiable := by
  letI := structureOn E (names H) H.F
  haveI : M ⊨ CTIPH := ⟨fun σ hσ => axiom_realized H he hS hσ⟩
  exact Theory.Model.isSatisfiable M

/-- Exact first-order target plus the direct NF interpretation, starting
from the Scott-shift model-existence premise for exactly ZF. -/
theorem exact_target_and_NF (cmp : Fml Empty 2)
    (h : BoffaSatisfiableWithRank ExactZF.ZF cmp) :
    CTIPH.IsSatisfiable ∧
      ∃ (M : Type) (hne : Nonempty M) (E : M → M → Prop),
        (∀ φ ∈ ExactZF.ZF, φ.eval E Empty.elim Fin.elim0) ∧
        ∃ H : SingleF E, NFModel H.collapsed := by
  obtain ⟨M,hne,E,hS,H,hNF⟩ := con_boffa_to_singleF_and_NF ExactZF.ZFplus cmp
    ExactZF.plus_source ExactZF.plus_union ExactZF.plus_empty ExactZF.plus_sep
    (ExactZF.boffa_to_plus cmp h)
  letI := hne
  have hZF : ∀ φ ∈ ExactZF.ZF, φ.eval E Empty.elim Fin.elim0 :=
    fun φ hφ => hS φ (ExactZF.ZF_subset hφ)
  have he : Extensional E := by
    simpa [extensionalitySentence,Fml.eval,Atom.eval,Fin.snoc,Extensional] using
      hZF _ ExactZF.Axiom.ext
  exact ⟨singleF_model H he hZF, M,hne,E,hZF,H,hNF⟩

end Target
end ExactFO
end StrictHomogeneity

#print axioms StrictHomogeneity.ExactFO.Target.exact_target_and_NF

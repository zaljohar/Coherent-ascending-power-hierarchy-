import StrictHomogeneity.MarkedConstruction
set_option linter.unusedSimpArgs false
namespace StrictHomogeneity.Marked.Exact
open FirstOrder Language DefinableMaps CoherentTagged Untagged ExactFO
inductive Name where
  | base
  | tier : ℕ → Name
  | num : ℕ → Name
  | emptyCode : ℕ → Name
  | omega
abbrev L := lang Name
abbrev T (n : ℕ) := Tm Name n
abbrev A (n : ℕ) := BF Name n
/-- Edge of a set-coded relation; pairs are actual Kuratowski pairs. -/
def edgeFO {n} (x y g : Tm Name n) : BF Name n :=
  .ex (orderedFO (v (Fin.last n)) (wk x) (wk y) ⊓ mem (v (Fin.last n)) (wk g))

theorem sat_edgeFO {M : Type} [(lang Name).Structure M] (hp : HasPairs (rel (C := Name) M))
    (he : Extensional (rel (C := Name) M)) {n} (x y g : Tm Name n) (w : Fin n → M) :
    sat (edgeFO x y g) w ↔ rel (C := Name) M (ordered hp (val x w) (val y w)) (val g w) := by
  simp [edgeFO,sat_orderedFO hp he]

/-- There is exactly one target y inside b for the fixed x. -/
def uniqueOut {n} (x b g : Tm Name n) : BF Name n :=
  .ex (.all ((mem (v (Fin.last (n+1))) (wk (wk b)) ⊓
    edgeFO (wk (wk x)) (v (Fin.last (n+1))) (wk (wk g))).iff
      (eq (v (Fin.last (n+1))) (v (Fin.last n).castSucc))))

/-- There is exactly one source x inside a for the fixed y. -/
def uniqueIn {n} (y a g : Tm Name n) : BF Name n :=
  .ex (.all ((mem (v (Fin.last (n+1))) (wk (wk a)) ⊓
    edgeFO (v (Fin.last (n+1))) (wk (wk y)) (wk (wk g))).iff
      (eq (v (Fin.last (n+1))) (v (Fin.last n).castSucc))))

theorem unique_iff {M : Type} (P : M → Prop) :
    (∃ y, ∀ z, P z ↔ z = y) ↔ ∃! y, P y := by
  constructor
  · rintro ⟨y,h⟩
    exact ⟨y,(h y).2 rfl,fun z hz => (h z).1 hz⟩
  · rintro ⟨y,hy,hu⟩
    exact ⟨y,fun z => ⟨hu z,fun h => h.symm ▸ hy⟩⟩

theorem sat_uniqueOut {M : Type} [(lang Name).Structure M] (hp : HasPairs (rel (C := Name) M))
    (he : Extensional (rel (C := Name) M)) {n} (x b g : Tm Name n) (w : Fin n → M) :
    sat (uniqueOut x b g) w ↔ ∃! y, rel (C := Name) M y (val b w) ∧
      rel (C := Name) M (ordered hp (val x w) y) (val g w) := by
  simp [uniqueOut,sat_edgeFO hp he,unique_iff]

theorem sat_uniqueIn {M : Type} [(lang Name).Structure M] (hp : HasPairs (rel (C := Name) M))
    (he : Extensional (rel (C := Name) M)) {n} (y a g : Tm Name n) (w : Fin n → M) :
    sat (uniqueIn y a g) w ↔ ∃! x, rel (C := Name) M x (val a w) ∧
      rel (C := Name) M (ordered hp x (val y w)) (val g w) := by
  simp [uniqueIn,sat_edgeFO hp he,unique_iff]

/-- The bijection conditions on the indicated domain and codomain. Any
extraneous graph entries can be discarded by pure Separation. -/
def bijFO {n} (a b g : Tm Name n) : BF Name n :=
  (.all (.imp (mem (v (Fin.last n)) (wk a))
    (uniqueOut (v (Fin.last n)) (wk b) (wk g)))) ⊓
  (.all (.imp (mem (v (Fin.last n)) (wk b))
    (uniqueIn (v (Fin.last n)) (wk a) (wk g))))

theorem sat_bijFO {M : Type} [(lang Name).Structure M] (hp : HasPairs (rel (C := Name) M))
    (he : Extensional (rel (C := Name) M)) {n} (a b g : Tm Name n) (w : Fin n → M) :
    sat (bijFO a b g) w ↔ CodedBijection hp (val a w) (val b w) (val g w) := by
  simp [bijFO,CodedBijection,sat_uniqueOut hp he,sat_uniqueIn hp he]

def equinoFO {n} (a b : Tm Name n) : BF Name n :=
  .ex (bijFO (wk a) (wk b) (v (Fin.last n)))

theorem sat_equinoFO {M : Type} [(lang Name).Structure M] (hp : HasPairs (rel (C := Name) M))
    (he : Extensional (rel (C := Name) M)) {n} (a b : Tm Name n) (w : Fin n → M) :
    sat (equinoFO a b) w ↔ Equinumerous hp (val a w) (val b w) := by
  simp [equinoFO,Equinumerous,sat_bijFO hp he]

def P {n : ℕ} (i : ℕ) : T n := c (.tier i)
def num {n : ℕ} (i : ℕ) : T n := c (.num i)
def e {n : ℕ} (i : ℕ) : T n := c (.emptyCode i)
def base {n : ℕ} : T n := c .base
def w {n : ℕ} : T n := c .omega

def zeroAx : A 0 := .all (mem (v 0) (num 0)).not
def numAx (i : ℕ) : A 0 := successorFO (num i) (num (i+1))
def markerZeroAx : A 0 := eq (e 0) (num 0)
def markerAx (i : ℕ) : A 0 := pairFO (e (i+1)) (num 0) (num (i+1))
def omegaAx : A 0 :=
  .all ((mem (v 0) w).iff (.all
    (.imp (mem (num 0) (v 1) ⊓
      (.all (.imp (mem (v 2) (v 1)) (.all (.imp (successorFO (v 2) (v 3)) (mem (v 3) (v 1)))))))
      (mem (v 0) (v 1)))))
def infinityAx : A 0 := .all (.imp (mem (v 0) w) (equinoFO (v 0) base).not)
def baseAx : A 0 := .all ((mem (v 0) (P 0)).iff
  (.ex (.ex (mem (v 1) base ⊓ pairFO (v 2) (v 1) (v 1) ⊓ pairFO (v 0) (num 0) (v 2)))))
def firstAx : A 0 := .all ((mem (v 0) (P 1)).iff (subFO (v 0) (P 0)))
def powerAx (i : ℕ) : A 0 := .all ((mem (v 0) (P (i+2))).iff
  ((subFO (v 0) (P (i+1)) ⊓ (eq (v 0) (num 0)).not) ⊔ eq (v 0) (e (i+1))))
def disjointAx (i j : ℕ) : A 0 := .all (.imp (mem (v 0) (P i)) (mem (v 0) (P j)).not)
def rangeAx (i : ℕ) : A 0 := .all (.imp (mem (v 0) (P i)) (mem (f (v 0)) (P (i+1))))
def injectAx (i : ℕ) : A 0 := .all (.all (.imp
  (mem (v 0) (P i) ⊓ mem (v 1) (P i) ⊓ eq (f (v 0)) (f (v 1))) (eq (v 0) (v 1))))
def surjectAx (i : ℕ) : A 0 := .all (.imp (mem (v 0) (P (i+1))) (.ex
  (mem (v 1) (P i) ⊓ eq (f (v 1)) (v 0))))
def predFO {n : ℕ} (i : ℕ) (x y : T n) : A n := mem x y ⊓ (eq y (e i)).not
def coherenceAx (i : ℕ) : A 0 := .all (.all (.imp
  (mem (v 0) (P i) ⊓ mem (v 1) (P (i+1)))
  ((predFO i (v 0) (v 1)).iff (predFO (i+1) (f (v 0)) (f (v 1))))))

inductive Axiom : A 0 → Prop where
  | ambient {φ} : φ ∈ ExactZF.ZF → Axiom (pure φ)
  | zero : Axiom zeroAx
  | num (i : ℕ) : Axiom (numAx i)
  | markerZero : Axiom markerZeroAx
  | marker (i : ℕ) : Axiom (markerAx i)
  | omega : Axiom omegaAx
  | infinity : Axiom infinityAx
  | base : Axiom baseAx
  | first : Axiom firstAx
  | power (i : ℕ) : Axiom (powerAx i)
  | disjoint (i j : ℕ) : i < j → Axiom (disjointAx i j)
  | range (i : ℕ) : Axiom (rangeAx i)
  | inject (i : ℕ) : Axiom (injectAx i)
  | surject (i : ℕ) : Axiom (surjectAx i)
  | coherence (i : ℕ) : Axiom (coherenceAx i)

def Theory : L.Theory := {φ | Axiom φ}

variable {M : Type} {E : M → M → Prop} [Nonempty M]
noncomputable def names (K : ZFKit E) (H : WeakBoffa.Ascending E) : Name → M
  | .base => Marked.A K (H.B 0)
  | .tier n => tiers K (p0 K (H.B 0)) n
  | .num n => numeral K n
  | .emptyCode n => marker K n
  | .omega => K.natDomain.w

theorem realized (K : ZFKit E) (H : WeakBoffa.Ascending E)
    (hS : ∀ φ ∈ ExactZF.ZF, φ.eval E Empty.elim Fin.elim0)
    (hinf : ∀ n, E n K.natDomain.w → ¬ Equinumerous K.pair n (H.B 0))
    {σ : A 0} (hσ : Axiom σ) :
    @Sentence.Realize (lang Name) M (ExactFO.structureOn E (names K H) (singleF K H)) σ := by
  letI := ExactFO.structureOn E (names K H) (singleF K H)
  change M ⊨ σ
  have hrel : rel (C := Name) M = E := rfl
  have hname : name M = names K H := rfl
  have hf : shift (C := Name) M = singleF K H := rfl
  have hp : HasPairs (rel (C := Name) M) := K.pair
  have he : Extensional (rel (C := Name) M) := K.ext
  cases hσ with
  | ambient h => exact (eval_pure _).2 (hS _ h)
  | zero => simpa [ExactFO.sentence_eval,zeroAx,num,hrel,hname,names,numeral] using K.zero_spec
  | num i => simpa [ExactFO.sentence_eval,numAx,num,hrel,hname,names,Successor,numeral] using K.succ_mem (numeral K i)
  | markerZero => rfl
  | marker i => simpa [ExactFO.sentence_eval,markerAx,e,num,hrel,hname,names,marker,numeral] using pair_mem K.pair K.zero (numeral K (i+1))
  | omega =>
    simp only [ExactFO.sentence_eval,omegaAx,sat_all,sat_iff,sat_mem,sat_imp,sat_inf,sat_successorFO,val_v,val_c,num,w,hrel,hname,names,numeral,Fin.snoc_last,Fin.snoc_castSucc]
    intro x
    rw [K.natDomain.spec]
    apply forall_congr'
    intro a
    have h : K.Inductive a ↔ E K.zero a ∧ ∀ z, E z a → ∀ y, Successor E z y → E y a := by
      constructor
      · intro hh
        exact ⟨hh.1,fun z hz y hy => (K.ext _ _ (fun t => (K.succ_mem z t).trans (hy t).symm)) ▸ hh.2 z hz⟩
      · intro hh
        exact ⟨hh.1,fun z hz => hh.2 z hz _ (K.succ_mem z)⟩
    rw [h]
    rfl
  | infinity =>
    simp only [ExactFO.sentence_eval,infinityAx,sat_all,sat_imp,sat_mem,sat_not,sat_equinoFO hp he,val_v,val_c,Fin.snoc_last,hrel,hname,names,base,w]
    intro n hn hh
    obtain ⟨g⟩ := (K.equino_iff _ _).1 hh
    exact hinf n hn (K.equinoOfInternal (g.trans (imgBij K _ _ _ (fun x y _ _ h => sing_injective K.pair h)).symm))
  | base =>
    simp only [ExactFO.sentence_eval,baseAx,sat_all,sat_iff,sat_mem,sat_ex,sat_inf,sat_pairFO,val_v,val_c,Fin.snoc_last,Fin.snoc_castSucc,hrel,hname,names,P,base,num,numeral]
    change ∀ y, E y (tiers K (p0 K (H.B 0)) 0) ↔ ∃ x s, (E x (Marked.A K (H.B 0)) ∧ (∀ z, E z s ↔ z = x ∨ z = x)) ∧ ∀ z, E z y ↔ z = K.zero ∨ z = s
    intro y
    rw [show tiers K (p0 K (H.B 0)) 0 = p0 K (H.B 0) from rfl, p0,img_mem K]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,sing K.pair x,⟨hx,by intro z; simp [sing_mem]⟩,pair_mem K.pair _ _⟩
    · rintro ⟨x,s,⟨hx,hs⟩,hy⟩
      have hs' : s = sing K.pair x := K.ext _ _ (fun z => (hs z).trans (by simp [sing_mem]))
      subst s
      exact ⟨x,hx,K.ext _ _ (fun z => (pair_mem K.pair _ _ z).trans (hy z).symm)⟩
  | first =>
    simpa [ExactFO.sentence_eval,firstAx,P,hrel,hname,names,tiers,IsPowerSet] using full_spec K (p0 K (H.B 0))
  | power i =>
    simpa [ExactFO.sentence_eval,powerAx,P,e,num,hrel,hname,names,numeral] using tier_succ K (p0 K (H.B 0)) i
  | disjoint i j hij =>
    simpa [ExactFO.sentence_eval,disjointAx,P,hrel,hname,names] using disjoint K (H.B 0) i j hij
  | range i =>
    simp [ExactFO.sentence_eval,rangeAx,P,hrel,hname,names,hf,Fin.snoc]
    intro x hx
    rw [singleF_step K H i ⟨x,hx⟩]
    exact (steps K H i ⟨x,hx⟩).property
  | inject i =>
    simp [ExactFO.sentence_eval,injectAx,P,hrel,hname,names,hf,Fin.snoc]
    intro x y hx hy h
    have hh : (steps K H i ⟨x,hx⟩).val = (steps K H i ⟨y,hy⟩).val :=
      (singleF_step K H i ⟨x,hx⟩).symm.trans (h.trans (singleF_step K H i ⟨y,hy⟩))
    exact congrArg Subtype.val ((steps K H i).injective (Subtype.ext hh))
  | surject i =>
    simp [ExactFO.sentence_eval,surjectAx,P,hrel,hname,names,hf,Fin.snoc]
    intro y hy
    obtain ⟨x,hx⟩ := (steps K H i).surjective ⟨y,hy⟩
    exact ⟨x.val,x.property,(singleF_step K H i x).trans (congrArg Subtype.val hx)⟩
  | coherence i =>
    simp [ExactFO.sentence_eval,coherenceAx,predFO,P,e,hrel,hname,names,hf,Fin.snoc]
    intro x y hx hy
    rw [singleF_step K H i ⟨x,hx⟩,singleF_step K H (i+1) ⟨y,hy⟩]
    exact (steps_coherent K H i ⟨x,hx⟩ ⟨y,hy⟩).symm

theorem boffa_to_marked (cmp : Fml Empty 2)
    (h : (ExactFO.Source.BoffaZF cmp).IsSatisfiable) : (Marked.Exact.Theory).IsSatisfiable := by
  obtain ⟨M,hne,E,hZF,hp,j,hj,hshift⟩ := ExactFO.Source.model_to_semantics cmp h
  letI := hne
  obtain ⟨K⟩ := kit_of_ZF hZF
  obtain ⟨κ,a,p,ha,hκ,hp',hjκ⟩ := hshift
  obtain ⟨g,hg⟩ := ((hjκ.2 (j a)).1 ((hj _ _).2 ha)).1
  let B : ℕ → M := fun n => match n with
    | 0 => a
    | n+1 => WeakBoffa.tower K.power p n
  have hB (n : ℕ) : IsPowerSet E (B (n+1)) (B n) := by
    cases n with
    | zero => exact hp'
    | succ n => exact WeakBoffa.tower_power K.power p n
  let seed : InternalBijection E (j (B 0)) (B 1) := codedToInternal hp K.ext hg
  let H := WeakBoffa.ascending K.ext K.sep j hj B hB seed
  have hinf := K.natDomain.boffa_not_finite j hj hp' seed
  letI := ExactFO.structureOn E (names K H) (singleF K H)
  haveI : M ⊨ Marked.Exact.Theory := ⟨fun σ hσ => realized K H hZF hinf hσ⟩
  exact FirstOrder.Language.Theory.Model.isSatisfiable M

end StrictHomogeneity.Marked.Exact

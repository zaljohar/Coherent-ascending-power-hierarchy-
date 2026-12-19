import StrictHomogeneity.ExactCTIPH

namespace StrictHomogeneity
open FirstOrder Language DefinableMaps CoherentTagged
namespace ExactFO
namespace Source

abbrev L := lang Empty
abbrev T (n : ℕ) := Tm Empty n
abbrev A (n : ℕ) := BF Empty n

/-- Edge of a set-coded relation; pairs are actual Kuratowski pairs. -/
def edgeFO {n} (x y g : T n) : A n :=
  .ex (orderedFO (v (Fin.last n)) (wk x) (wk y) ⊓ mem (v (Fin.last n)) (wk g))

theorem sat_edgeFO {M : Type} [L.Structure M] (hp : HasPairs (rel (C := Empty) M))
    (he : Extensional (rel (C := Empty) M)) {n} (x y g : T n) (w : Fin n → M) :
    sat (edgeFO x y g) w ↔ rel (C := Empty) M (ordered hp (val x w) (val y w)) (val g w) := by
  simp [edgeFO,sat_orderedFO hp he]

/-- There is exactly one target y inside b for the fixed x. -/
def uniqueOut {n} (x b g : T n) : A n :=
  .ex (.all ((mem (v (Fin.last (n+1))) (wk (wk b)) ⊓
    edgeFO (wk (wk x)) (v (Fin.last (n+1))) (wk (wk g))).iff
      (eq (v (Fin.last (n+1))) (v (Fin.last n).castSucc))))

/-- There is exactly one source x inside a for the fixed y. -/
def uniqueIn {n} (y a g : T n) : A n :=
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

theorem sat_uniqueOut {M : Type} [L.Structure M] (hp : HasPairs (rel (C := Empty) M))
    (he : Extensional (rel (C := Empty) M)) {n} (x b g : T n) (w : Fin n → M) :
    sat (uniqueOut x b g) w ↔ ∃! y, rel (C := Empty) M y (val b w) ∧
      rel (C := Empty) M (ordered hp (val x w) y) (val g w) := by
  simp [uniqueOut,sat_edgeFO hp he,unique_iff]

theorem sat_uniqueIn {M : Type} [L.Structure M] (hp : HasPairs (rel (C := Empty) M))
    (he : Extensional (rel (C := Empty) M)) {n} (y a g : T n) (w : Fin n → M) :
    sat (uniqueIn y a g) w ↔ ∃! x, rel (C := Empty) M x (val a w) ∧
      rel (C := Empty) M (ordered hp x (val y w)) (val g w) := by
  simp [uniqueIn,sat_edgeFO hp he,unique_iff]

/-- The bijection conditions on the indicated domain and codomain. Any
extraneous graph entries can be discarded by pure Separation. -/
def bijFO {n} (a b g : T n) : A n :=
  (.all (.imp (mem (v (Fin.last n)) (wk a))
    (uniqueOut (v (Fin.last n)) (wk b) (wk g)))) ⊓
  (.all (.imp (mem (v (Fin.last n)) (wk b))
    (uniqueIn (v (Fin.last n)) (wk a) (wk g))))

theorem sat_bijFO {M : Type} [L.Structure M] (hp : HasPairs (rel (C := Empty) M))
    (he : Extensional (rel (C := Empty) M)) {n} (a b g : T n) (w : Fin n → M) :
    sat (bijFO a b g) w ↔ CodedBijection hp (val a w) (val b w) (val g w) := by
  simp [bijFO,CodedBijection,sat_uniqueOut hp he,sat_uniqueIn hp he]

def equinoFO {n} (a b : T n) : A n :=
  .ex (bijFO (wk a) (wk b) (v (Fin.last n)))

theorem sat_equinoFO {M : Type} [L.Structure M] (hp : HasPairs (rel (C := Empty) M))
    (he : Extensional (rel (C := Empty) M)) {n} (a b : T n) (w : Fin n → M) :
    sat (equinoFO a b) w ↔ Equinumerous hp (val a w) (val b w) := by
  simp [equinoFO,Equinumerous,sat_bijFO hp he]

/-- Scott cardinal with respect to a chosen pure strict-rank comparison
formula cmp. The theorem is uniform in cmp, hence also its ordinary
ZF strict-rank instance. -/
def scottFO {n} (cmp : Fml Empty 2) (κ a : T n) : A n :=
  (.ex (mem (v (Fin.last n)) (wk κ))) ⊓
  (.all ((mem (v (Fin.last n)) (wk κ)).iff
    (equinoFO (v (Fin.last n)) (wk a) ⊓
      (.all (.imp (equinoFO (v (Fin.last (n+1))) (wk (wk a)))
        ((compileAt cmp ![v (Fin.last (n+1)),v (Fin.last n).castSucc]).not))))))

theorem sat_scottFO {M : Type} [L.Structure M] (hp : HasPairs (rel (C := Empty) M))
    (he : Extensional (rel (C := Empty) M)) {n}
    (cmp : Fml Empty 2) (κ a : T n) (w : Fin n → M) :
    sat (scottFO cmp κ a) w ↔ ScottOf hp
      (fun x y => cmp.eval (rel (C := Empty) M) Empty.elim ![x,y]) (val κ w) (val a w) := by
  simp only [scottFO,ScottOf,sat_inf,sat_ex,sat_mem,sat_all,sat_iff,sat_imp,sat_not,sat_equinoFO hp he,eval_compileAt,val_v,val_wk,Fin.snoc_last,Fin.snoc_castSucc]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro x
  apply iff_congr Iff.rfl
  apply and_congr_right
  intro _
  apply forall_congr'
  intro y
  apply imp_congr_right
  intro _
  apply not_congr
  have hv : (fun i : Fin 2 => val (![v (C := Empty) (Fin.last (n+1)),v (Fin.last n).castSucc] i)
      (Fin.snoc (Fin.snoc w x) y)) = ![y,x] := by
    funext i; fin_cases i <;> simp
  rw [hv]

def powerFO {n} (a b : T n) : A n :=
  .all ((mem (v (Fin.last n)) (wk a)).iff (subFO (v (Fin.last n)) (wk b)))
theorem sat_powerFO {M : Type} [L.Structure M] {n} (a b : T n) (w : Fin n → M) :
    sat (powerFO a b) w ↔ IsPowerSet (rel (C := Empty) M) (val a w) (val b w) := by
  simp [powerFO,IsPowerSet]

def bijectiveAx : A 0 :=
  (.all (.all (.imp (eq (f (v 0)) (f (v 1))) (eq (v 0) (v 1))))) ⊓
  (.all (.ex (eq (f (v 1)) (v 0))))
def automorphismAx : A 0 :=
  .all (.all ((mem (v 0) (v 1)).iff (mem (f (v 0)) (f (v 1)))))
def cardinalAx (cmp : Fml Empty 2) : A 0 :=
  .ex (.ex (.ex (mem (v 1) (v 0) ⊓
    (scottFO cmp (v 0) (v 1) ⊓ (powerFO (v 2) (v 1) ⊓ scottFO cmp (f (v 0)) (v 2))))))

theorem eval_bijectiveAx {M : Type} [L.Structure M] :
    M ⊨ bijectiveAx ↔ Function.Bijective (shift (C := Empty) M) := by
  simp [sentence_eval,bijectiveAx,Function.Bijective,Function.Injective,Function.Surjective,Fin.snoc]
theorem eval_automorphismAx {M : Type} [L.Structure M] :
    M ⊨ automorphismAx ↔ ∀ x y, rel (C := Empty) M x y ↔
      rel (C := Empty) M (shift (C := Empty) M x) (shift (C := Empty) M y) := by
  simp [sentence_eval,automorphismAx,Fin.snoc]

inductive Axiom (cmp : Fml Empty 2) : A 0 → Prop where
  | ambient {φ} : φ ∈ ExactZF.ZF → Axiom cmp (pure φ)
  | bijective : Axiom cmp bijectiveAx
  | automorphism : Axiom cmp automorphismAx
  | cardinal : Axiom cmp (cardinalAx cmp)

def BoffaZF (cmp : Fml Empty 2) : L.Theory := {φ | Axiom cmp φ}

theorem model_to_semantics (cmp : Fml Empty 2) (h : (BoffaZF cmp).IsSatisfiable) :
    BoffaSatisfiableWithRank ExactZF.ZF cmp := by
  obtain ⟨M⟩ := h
  let E := rel (C := Empty) M
  have hreal {φ : A 0} (ha : Axiom cmp φ) : M ⊨ φ :=
    Theory.realize_sentence_of_mem (BoffaZF cmp) ha
  have hS : ∀ φ ∈ ExactZF.ZF, φ.eval E Empty.elim Fin.elim0 := by
    intro φ hφ
    exact (eval_pure φ).1 (hreal (.ambient hφ))
  have he : Extensional E := by
    simpa [extensionalitySentence,Fml.eval,Atom.eval,Fin.snoc,Extensional] using hS _ ExactZF.Axiom.ext
  let hp := (eval_pairingSentence (E := E)).1 (hS _ ExactZF.Axiom.pair)
  let j : M ≃ M := Equiv.ofBijective (shift (C := Empty) M)
    ((eval_bijectiveAx).1 (hreal .bijective))
  have hj : ∀ x y, E (j x) (j y) ↔ E x y :=
    fun x y => ((eval_automorphismAx).1 (hreal .automorphism) x y).symm
  have hc := hreal (Axiom.cardinal (cmp := cmp))
  rw [sentence_eval] at hc
  simp only [cardinalAx,sat_ex,sat_inf,sat_mem,sat_scottFO hp he,sat_powerFO,val_v,
    val_f] at hc
  refine ⟨M,inferInstance,E,hS,hp,j,hj,?_⟩
  -- The finite contexts here have exactly κ, a and c as their entries.
  simpa [ScottShift,E,j,Fin.snoc] using hc

/-- Literal first-order relative satisfiability, and direct NF on the
actual tagged base. Completeness/soundness give the usual Con implication. -/
theorem boffaZF_to_CTIPH_and_NF (cmp : Fml Empty 2)
    (h : (BoffaZF cmp).IsSatisfiable) :
    Target.CTIPH.IsSatisfiable ∧
      ∃ (M : Type) (_ : Nonempty M) (E : M → M → Prop),
        (∀ φ ∈ ExactZF.ZF, φ.eval E Empty.elim Fin.elim0) ∧
        ∃ H : SingleF E, NFModel H.collapsed :=
  Target.exact_target_and_NF cmp (model_to_semantics cmp h)

end Source
end ExactFO
end StrictHomogeneity

#print axioms StrictHomogeneity.ExactFO.Source.boffaZF_to_CTIPH_and_NF

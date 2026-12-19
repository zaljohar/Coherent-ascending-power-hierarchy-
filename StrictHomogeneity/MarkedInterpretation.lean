import StrictHomogeneity.MarkedExact

namespace StrictHomogeneity.Marked.Exact
open FirstOrder Language DefinableMaps CoherentTagged Untagged ExactFO
set_option linter.unusedSimpArgs false
variable {M : Type} [Nonempty M] [(lang Name).Structure M]
local notation "R" => rel (C := Name) M
local notation "B" => (fun i => name M (Name.tier i))
local notation "d" => (fun i => name M (Name.emptyCode i))
local notation "z" => name M (Name.num 0)
local notation "F" => shift (C := Name) M

theorem interpret_model (h : ∀ σ, Axiom σ → M ⊨ σ) :
    NFModel (fun x y : {x // R x (B 0)} => R x.val (F y.val) ∧ F y.val ≠ d 0) := by
  have hZF : ∀ φ ∈ ExactZF.ZF, φ.eval R Empty.elim Fin.elim0 :=
    fun φ hφ => (eval_pure φ).1 (h _ (.ambient hφ))
  obtain ⟨K⟩ := kit_of_ZF hZF
  have hz : ∀ x, ¬ R x z := by
    simpa [ExactFO.sentence_eval,zeroAx,num,Fin.snoc] using h _ .zero
  have he0 : d 0 = z := by
    simpa [ExactFO.sentence_eval,markerZeroAx,e,num] using h _ .markerZero
  have hs1 : Successor R z (name M (Name.num 1)) := by
    simpa [ExactFO.sentence_eval,numAx,num] using h _ (.num 0)
  have hm (i : ℕ) : ∀ x, R x (d (i+1)) ↔ x = z ∨ x = name M (Name.num (i+1)) := by
    simpa [ExactFO.sentence_eval,markerAx,e,num] using h _ (.marker i)
  have hbase : ∀ y, R y (B 0) → R z y := by
    have hh := h _ .base
    simp only [ExactFO.sentence_eval,baseAx,sat_all,sat_iff,sat_mem,sat_ex,sat_inf,sat_pairFO,val_v,val_c,P,base,num] at hh
    intro y hy
    obtain ⟨x,s,⟨_,_⟩,hy'⟩ := (hh y).1 hy
    exact (hy' z).2 (Or.inl rfl)
  have hp : IsPowerSet R (B 1) (B 0) := by
    simpa [ExactFO.sentence_eval,firstAx,P,IsPowerSet,Fin.snoc] using h _ .first
  have hpow (i : ℕ) (y : M) : R y (B (i+2)) ↔
      ((∀ x, R x y → R x (B (i+1))) ∧ y ≠ z) ∨ y = d (i+1) := by
    simpa [ExactFO.sentence_eval,powerAx,P,e,num,Fin.snoc] using
      (show ∀ y, _ from (by
        have hh := h _ (.power i)
        simpa [ExactFO.sentence_eval,powerAx,P,e,num,Fin.snoc] using hh : ∀ y, R y (B (i+2)) ↔
          ((∀ x, R x y → R x (B (i+1))) ∧ y ≠ z) ∨ y = d (i+1))) y
  have hd (i j : ℕ) (hij : i < j) : ∀ y, R y (B i) → ¬ R y (B j) := by
    simpa [ExactFO.sentence_eval,disjointAx,P,Fin.snoc] using h _ (.disjoint i j hij)
  have hz1 : R z (B 1) := (hp z).2 (fun x hx => False.elim (hz x hx))
  have hnon (i : ℕ) : ¬ (∀ x, R x (d (i+1)) → R x (B (i+1))) := by
    intro hh
    cases i with
    | zero =>
      have h1 := hh _ ((hm 0 _).2 (Or.inr rfl))
      have h0 := (hp _).1 h1 _ ((hs1 z).2 (Or.inr rfl))
      exact hz z (hbase z h0)
    | succ i =>
      exact hd 1 (i+2) (by omega) z hz1 (hh _ ((hm (i+1) z).2 (Or.inl rfl)))
  have hrange (i : ℕ) : ∀ x, R x (B i) → R (F x) (B (i+1)) := by
    simpa [ExactFO.sentence_eval,rangeAx,P,Fin.snoc] using h _ (.range i)
  have hinj (i : ℕ) : ∀ x y, (R x (B i) ∧ R y (B i)) ∧ F x = F y → x = y := by
    simpa [ExactFO.sentence_eval,injectAx,P,Fin.snoc] using h _ (.inject i)
  have hsurj (i : ℕ) : ∀ y, R y (B (i+1)) → ∃ x, R x (B i) ∧ F x = y := by
    simpa [ExactFO.sentence_eval,surjectAx,P,Fin.snoc] using h _ (.surject i)
  have hcoh (i : ℕ) : ∀ x y, R x (B i) ∧ R y (B (i+1)) →
      (R x y ∧ y ≠ d i ↔ R (F x) (F y) ∧ F y ≠ d (i+1)) := by
    simpa [ExactFO.sentence_eval,coherenceAx,predFO,P,e,Fin.snoc] using h _ (.coherence i)
  let step (i : ℕ) : {x // R x (B i)} ≃ {x // R x (B (i+1))} :=
    Equiv.ofBijective (fun x => ⟨F x.val,hrange i _ x.property⟩)
      ⟨fun x y he => Subtype.ext (hinj i _ _ ⟨⟨x.property,y.property⟩,congrArg Subtype.val he⟩),
        fun y => by obtain ⟨x,hx,he⟩ := hsurj i _ y.property; exact ⟨⟨x,hx⟩,Subtype.ext he⟩⟩
  have hmemb (i : ℕ) : R (d i) (B (i+1)) := by
    cases i with
    | zero => exact he0.symm ▸ hz1
    | succ i => exact (hpow i _).2 (Or.inr rfl)
  have ordinary (i : ℕ) (y : M) (hy : R y (B (i+1))) (hn : y ≠ d i) :
      (∀ x, R x y → R x (B i)) ∧ y ≠ z := by
    cases i with
    | zero => exact ⟨(hp _).1 hy,fun hh => hn (hh.trans he0.symm)⟩
    | succ i => exact ((hpow i _).1 hy).resolve_right hn
  have hrep (i : ℕ) (a : M) (ha : ∀ x, R x a → R x (B i)) :
      ∃ y, R y (B (i+1)) ∧ ∀ x, R x (B i) → (R x y ∧ y ≠ d i ↔ R x a) := by
    by_cases hzero : a = z
    · exact ⟨d i,hmemb i,fun x _ => iff_of_false (fun hh => hh.2 rfl) (fun hh => hz x (hzero ▸ hh))⟩
    · have hn : a ≠ d i := by
        cases i with
        | zero => exact fun hh => hzero (hh.trans he0)
        | succ i => exact fun hh => hnon i (hh ▸ ha)
      have hy : R a (B (i+1)) := by
        cases i with
        | zero => exact (hp _).2 ha
        | succ i => exact (hpow i a).2 (Or.inl ⟨ha,hzero⟩)
      exact ⟨a,hy,fun x _ => by simp [hn]⟩
  have hext (i : ℕ) (a b : M) (ha : R a (B (i+1))) (hb : R b (B (i+1)))
      (hh : ∀ x, R x (B i) → (R x a ∧ a ≠ d i ↔ R x b ∧ b ≠ d i)) : a = b := by
    by_cases h1 : a = d i <;> by_cases h2 : b = d i
    · exact h1.trans h2.symm
    · have ho := ordinary i b hb h2
      exfalso
      apply ho.2
      apply K.ext
      intro x
      exact iff_of_false (fun hx => ((hh x (ho.1 x hx)).2 ⟨hx,h2⟩).2 h1) (hz x)
    · have ho := ordinary i a ha h1
      exfalso
      apply ho.2
      apply K.ext
      intro x
      exact iff_of_false (fun hx => ((hh x (ho.1 x hx)).1 ⟨hx,h1⟩).2 h2) (hz x)
    · apply K.ext
      intro x
      constructor
      · intro hx
        exact ((hh x ((ordinary i a ha h1).1 x hx)).1 ⟨hx,h1⟩).1
      · intro hx
        exact ((hh x ((ordinary i b hb h2).1 x hx)).2 ⟨hx,h2⟩).1
  let H : Hierarchy R := ⟨B,d,step,hrep,hext,fun i x y => (hcoh i _ _ ⟨x.property,y.property⟩).symm⟩
  have hne : Nonempty (H.Carrier 0) := ⟨(step 0).symm ⟨z,hz1⟩⟩
  exact ⟨hne,H.extensionality,H.comprehension K.sep⟩

/-- The represented NF-empty object is precisely the inverse image of the
first empty marker. This is a claim about every exact hierarchy model. -/
theorem interpreted_empty (h : ∀ σ, Axiom σ → M ⊨ σ) :
    ∃! y : {x // R x (B 0)}, ∀ x : {x // R x (B 0)}, ¬ (R x.val (F y.val) ∧ F y.val ≠ d 0) := by
  have hz : ∀ x, ¬ R x z := by
    simpa [ExactFO.sentence_eval,zeroAx,num,Fin.snoc] using h _ .zero
  have he0 : d 0 = z := by
    simpa [ExactFO.sentence_eval,markerZeroAx,e,num] using h _ .markerZero
  have hp : IsPowerSet R (B 1) (B 0) := by
    simpa [ExactFO.sentence_eval,firstAx,P,IsPowerSet,Fin.snoc] using h _ .first
  have hsurj : ∀ y, R y (B 1) → ∃ x, R x (B 0) ∧ F x = y := by
    simpa [ExactFO.sentence_eval,surjectAx,P,Fin.snoc] using h _ (.surject 0)
  obtain ⟨x,hx,hF⟩ := hsurj z ((hp z).2 (fun u hu => False.elim (hz u hu)))
  let y : {x // R x (B 0)} := ⟨x,hx⟩
  have hy (u : {x // R x (B 0)}) : ¬ (R u.val (F y.val) ∧ F y.val ≠ d 0) :=
    fun hh => hh.2 (hF.trans he0.symm)
  refine ⟨y,hy,fun b hb => ?_⟩
  exact (interpret_model h).extensionality b y (fun u => iff_of_false (hb u) (hy u))

theorem marked_to_NF (h : Marked.Exact.Theory.IsSatisfiable) : WeakBoffa.NFTheory.IsSatisfiable := by
  obtain ⟨M⟩ := h
  exact WeakBoffa.nf_satisfiable (interpret_model (M := M)
    (fun σ hσ => FirstOrder.Language.Theory.realize_sentence_of_mem Marked.Exact.Theory hσ))

theorem boffa_to_marked_and_NF (cmp : Fml Empty 2)
    (h : (ExactFO.Source.BoffaZF cmp).IsSatisfiable) :
    Marked.Exact.Theory.IsSatisfiable ∧ WeakBoffa.NFTheory.IsSatisfiable :=
  ⟨boffa_to_marked cmp h,marked_to_NF (boffa_to_marked cmp h)⟩

end StrictHomogeneity.Marked.Exact
#print axioms StrictHomogeneity.Marked.Exact.boffa_to_marked
#print axioms StrictHomogeneity.Marked.Exact.interpret_model
#print axioms StrictHomogeneity.Marked.Exact.boffa_to_marked_and_NF
#print axioms StrictHomogeneity.Marked.Exact.interpreted_empty

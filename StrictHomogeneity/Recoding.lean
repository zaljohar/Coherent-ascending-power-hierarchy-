import StrictHomogeneity.DefinableBijections

namespace StrictHomogeneity
namespace DefinableMaps

variable {M : Type} {E : M → M → Prop}

def HasPairs (E : M → M → Prop) : Prop :=
  ∀ a b, ∃ c, ∀ x, E x c ↔ x = a ∨ x = b

noncomputable def pair (hp : HasPairs E) (a b : M) : M :=
  Classical.choose (hp a b)

theorem pair_mem (hp : HasPairs E) (a b x : M) :
    E x (pair hp a b) ↔ x = a ∨ x = b := Classical.choose_spec (hp a b) x

noncomputable def sing (hp : HasPairs E) (a : M) : M := pair hp a a

theorem sing_mem (hp : HasPairs E) (a x : M) : E x (sing hp a) ↔ x = a := by
  simp [sing, pair_mem]

/-- A particularly simple injective code: the singleton of {x,{x}}.
Unlike the ordered-pair code, the doubleton {x,{x}} is already injective
when singleton cycles are excluded. We use ordered pairs below to avoid
requiring any stronger cycle argument. -/
noncomputable def ordered (hp : HasPairs E) (a b : M) :=
  pair hp (sing hp a) (pair hp a b)

theorem sing_injective (hp : HasPairs E) : Function.Injective (sing hp) := by
  intro a b h
  exact (sing_mem hp b a).1 (h ▸ (sing_mem hp a a).2 rfl)

theorem ordered_injective (hp : HasPairs E) :
    Function.Injective (fun x : M × M => ordered hp x.1 x.2) := by
  intro x y h
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  change pair hp (sing hp a) (pair hp a b) = pair hp (sing hp c) (pair hp c d) at h
  have h1 : sing hp a = sing hp c ∨ sing hp a = pair hp c d := by
    apply (pair_mem hp _ _ _).1
    rw [← h]
    exact (pair_mem hp _ _ _).2 (Or.inl rfl)
  have hac : a = c := by
    rcases h1 with h1|h1
    · exact sing_injective hp h1
    · exact (sing_mem hp a c).1 (h1.symm ▸ (pair_mem hp c d c).2 (Or.inl rfl)) |>.symm
  subst c
  have h2 : pair hp a b = sing hp a ∨ pair hp a b = pair hp a d := by
    apply (pair_mem hp _ _ _).1
    rw [← h]
    exact (pair_mem hp _ _ _).2 (Or.inr rfl)
  have h3 : pair hp a d = sing hp a ∨ pair hp a d = pair hp a b := by
    apply (pair_mem hp _ _ _).1
    rw [h]
    exact (pair_mem hp _ _ _).2 (Or.inr rfl)
  have hba : b = a ∨ b = d := by
    rcases h2 with h2|h2
    · exact Or.inl ((sing_mem hp a b).1 (h2 ▸ (pair_mem hp a b b).2 (Or.inr rfl)))
    · exact (pair_mem hp a d b).1 (h2 ▸ (pair_mem hp a b b).2 (Or.inr rfl))
  have hda : d = a ∨ d = b := by
    rcases h3 with h3|h3
    · exact Or.inl ((sing_mem hp a d).1 (h3 ▸ (pair_mem hp a d d).2 (Or.inr rfl)))
    · exact (pair_mem hp a b d).1 (h3 ▸ (pair_mem hp a d d).2 (Or.inr rfl))
  have hbd : b = d := by
    rcases hba with rfl|hbd
    · rcases hda with hda|hda
      · exact hda.symm
      · exact hda.symm
    · exact hbd
  exact Prod.ext rfl hbd

theorem def_pair (hp : HasPairs E) (he : Extensional E) {n : ℕ}
    (a b c : Atom M n) :
    Def E (fun v => pair hp (a.eval id v) (b.eval id v) = c.eval id v) := by
  apply def_congr (def_all (def_iff
    (def_mem (.var (Fin.last n)) (c.rename Fin.castSucc))
    (def_or (def_eq (.var (Fin.last n)) (a.rename Fin.castSucc))
      (def_eq (.var (Fin.last n)) (b.rename Fin.castSucc)))))
  intro v
  have hv (x : M) : Fin.snoc v x ∘ Fin.castSucc = v := by funext i; simp
  simp only [Atom.eval_rename, hv, show ∀ x : M, (Atom.var (Fin.last n) : Atom M (n+1)).eval id (Fin.snoc v x) = x from fun x => by simp [Atom.eval]]
  exact ⟨fun h => he _ _ (fun x => (pair_mem hp _ _ x).trans (h x).symm),
    fun h x => h ▸ pair_mem hp _ _ x⟩

theorem def_ordered (hp : HasPairs E) (he : Extensional E) {n : ℕ}
    (a b c : Atom M n) :
    Def E (fun v => ordered hp (a.eval id v) (b.eval id v) = c.eval id v) := by
  apply def_congr (def_ex (def_ex (def_and
    (def_pair hp he ((a.rename Fin.castSucc).rename Fin.castSucc)
      ((a.rename Fin.castSucc).rename Fin.castSucc) (.var (Fin.last n).castSucc))
    (def_and (def_pair hp he ((a.rename Fin.castSucc).rename Fin.castSucc)
      ((b.rename Fin.castSucc).rename Fin.castSucc) (.var (Fin.last (n+1))))
      (def_pair hp he (.var (Fin.last n).castSucc) (.var (Fin.last (n+1)))
        ((c.rename Fin.castSucc).rename Fin.castSucc))))))
  intro v
  have hv (x y : M) : Fin.snoc (Fin.snoc v x) y ∘ Fin.castSucc ∘ Fin.castSucc = v := by
    funext i; simp
  simp only [Atom.eval_rename, Function.comp_assoc, hv]
  simp only [Atom.eval, Fin.snoc_last, Fin.snoc_castSucc]
  change (∃ s t, pair hp (a.eval id v) (a.eval id v) = s ∧ pair hp (a.eval id v) (b.eval id v) = t ∧ pair hp s t = c.eval id v) ↔ _
  simp [ordered, sing, Atom.eval]

noncomputable def recode (hp : HasPairs E) (x : M) :=
  sing hp (ordered hp x (sing hp x))

theorem recode_injective (hp : HasPairs E) : Function.Injective (recode hp) := by
  intro x y h
  have hh := sing_injective hp h
  exact congrArg Prod.fst (ordered_injective hp (a₁ := (x,sing hp x)) (a₂ := (y,sing hp y)) hh)

theorem recode_definable (hp : HasPairs E) (he : Extensional E) :
    DefMap E (recode hp) := by
  apply def_congr (def_ex (def_ex (def_and (def_pair hp he (.var 0) (.var 0) (.var 2))
    (def_and (def_ordered hp he (.var 0) (.var 2) (.var 3))
      (def_pair hp he (.var 3) (.var 3) (.var 1))))))
  intro v
  change (∃ s t, pair hp (v 0) (v 0) = s ∧ ordered hp (v 0) s = t ∧
      pair hp t t = v 1) ↔ recode hp (v 0) = v 1
  simp [recode, sing]

/-- Each recoded element has exactly one member, and this member has two
distinct members. -/
theorem recode_shape (hp : HasPairs E) (hn : ∀ x, ¬ E x x) (x : M) :
    ∃ z, (∀ u, E u (recode hp x) ↔ u = z) ∧ ∃ a b, a ≠ b ∧ E a z ∧ E b z := by
  refine ⟨ordered hp x (sing hp x), sing_mem hp _, sing hp x, pair hp x (sing hp x), ?_, ?_, ?_⟩
  · intro h
    have hm : E (sing hp x) (sing hp x) := by
      exact (congrArg (E (sing hp x)) h.symm).mp ((pair_mem hp x (sing hp x) (sing hp x)).2 (Or.inr rfl))
    exact hn _ hm
  · exact (pair_mem hp _ _ _).2 (Or.inl rfl)
  · exact (pair_mem hp _ _ _).2 (Or.inr rfl)

noncomputable def recodedBijection (hp : HasPairs E) (he : Extensional E)
    (hr : ParamReplacement E) (a : M) :
    ∃ b, Nonempty (InternalBijection E a b) ∧
      (∀ y, E y b ↔ ∃ x, E x a ∧ recode hp x = y) := by
  obtain ⟨b,hb⟩ := image_exists hr (recode_definable hp he) a
  let f : {x // E x a} → {x // E x b} :=
    fun x => ⟨recode hp x.val, (hb _).2 ⟨x.val,x.property,rfl⟩⟩
  have hi : Function.Injective f := fun x y h =>
    Subtype.ext (recode_injective hp (congrArg Subtype.val h))
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx,hxy⟩ := (hb _).1 y.property
    exact ⟨⟨x,hx⟩, Subtype.ext hxy⟩
  let h := Equiv.ofBijective f ⟨hi,hs⟩
  refine ⟨b, ⟨⟨h, ?_⟩⟩, hb⟩
  apply def_congr (def_and (def_mem (.var 0) (.constant a)) (recode_definable hp he))
  intro v
  change E (v 0) a ∧ recode hp (v 0) = v 1 ↔
    ∃ hx : E (v 0) a, recode hp (v 0) = v 1
  exact and_comm.trans (by simp [and_comm])

end DefinableMaps
end StrictHomogeneity

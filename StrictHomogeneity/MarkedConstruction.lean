import StrictHomogeneity.MarkedAscending

namespace StrictHomogeneity.Marked
open DefinableMaps CoherentTagged Untagged
variable {M : Type} [Nonempty M] {E : M → M → Prop}
variable (K : ZFKit E)

noncomputable def img (f : M → M) (hf : DefMap E f) (a : M) :=
  Classical.choose (DefinableMaps.image_exists K.rep hf a)
theorem img_mem (f : M → M) (hf : DefMap E f) (a y : M) :
    E y (img K f hf a) ↔ ∃ x, E x a ∧ f x = y :=
  Classical.choose_spec (DefinableMaps.image_exists K.rep hf a) y

noncomputable def imgBij (f : M → M) (hf : DefMap E f) (a : M)
    (hi : ∀ x y, E x a → E y a → f x = f y → x = y) :
    InternalBijection E a (img K f hf a) := by
  let g : {x // E x a} → {y // E y (img K f hf a)} :=
    fun x => ⟨f x.val,(img_mem K f hf a _).2 ⟨x.val,x.property,rfl⟩⟩
  have h : Function.Bijective g := ⟨fun x y h => Subtype.ext (hi _ _ x.property y.property (congrArg Subtype.val h)),fun y => by
    obtain ⟨x,hx,he⟩ := (img_mem K f hf a _).1 y.property
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩⟩
  refine ⟨Equiv.ofBijective g h,?_⟩
  apply def_congr (def_and (def_mem (.var 0) (.constant a)) hf)
  intro v
  change (E (v 0) a ∧ f (v 0) = v 1) ↔ ∃ hx : E (v 0) a, f (v 0) = v 1
  simp

noncomputable def tag (x : M) := pair K.pair K.zero (sing K.pair x)
theorem sing_ne_zero (x : M) : sing K.pair x ≠ K.zero :=
  fun h => K.zero_spec x (h ▸ (sing_mem K.pair x x).2 rfl)

theorem tag_inj : Function.Injective (tag K) := by
  intro x y h
  change pair K.pair K.zero (sing K.pair x) = pair K.pair K.zero (sing K.pair y) at h
  have hh := (pair_mem K.pair K.zero (sing K.pair y) (sing K.pair x)).1
    (h ▸ (pair_mem K.pair K.zero (sing K.pair x) (sing K.pair x)).2 (Or.inr rfl))
  exact sing_injective K.pair (hh.resolve_left (sing_ne_zero K x))

theorem def_sing : DefMap E (sing K.pair) := def_pair K.pair K.ext (.var 0) (.var 0) (.var 1)
theorem def_tag : DefMap E (tag K) := by
  apply def_congr (def_ex (def_and (def_pair K.pair K.ext (.var 0) (.var 0) (.var 2))
    (def_pair K.pair K.ext (.constant K.zero) (.var 2) (.var 1))))
  intro v
  change (∃ z, sing K.pair (v 0) = z ∧ pair K.pair K.zero z = v 1) ↔ tag K (v 0) = v 1
  simp [tag]

noncomputable def numeral : ℕ → M
  | 0 => K.zero
  | n+1 => K.succ (numeral n)

theorem num_ne_zero (n : ℕ) : numeral K (n+1) ≠ K.zero := K.succ_ne_zero _
theorem num_pos (n : ℕ) : E K.zero (numeral K (n+1)) := by
  induction n with
  | zero => exact (K.succ_mem _ _).2 (Or.inr rfl)
  | succ n ih => exact (K.succ_mem _ _).2 (Or.inl ih)
theorem num_inj : Function.Injective (numeral K) := by
  intro a
  induction a with
  | zero =>
    intro b h
    cases b with
    | zero => rfl
    | succ b => exact False.elim (num_ne_zero K b h.symm)
  | succ a ih =>
    intro b h
    cases b with
    | zero => exact False.elim (num_ne_zero K a h)
    | succ b => exact congrArg Nat.succ (ih (K.succ_injective h))

noncomputable def marker : ℕ → M
  | 0 => K.zero
  | n+1 => pair K.pair K.zero (numeral K (n+1))

theorem marker_pos (n : ℕ) : E K.zero (marker K (n+1)) :=
  (pair_mem K.pair _ _ _).2 (Or.inl rfl)
theorem marker_ne_zero (n : ℕ) : marker K (n+1) ≠ K.zero :=
  fun h => K.zero_spec _ (h ▸ marker_pos K n)
theorem marker_inj : Function.Injective (marker K) := by
  intro a b h
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => exact False.elim (marker_ne_zero K b h.symm)
  | succ a =>
    cases b with
    | zero => exact False.elim (marker_ne_zero K a h)
    | succ b =>
      change pair K.pair K.zero (numeral K (a+1)) = pair K.pair K.zero (numeral K (b+1)) at h
      have hh := (pair_mem K.pair K.zero (numeral K (b+1)) (numeral K (a+1))).1
        (h ▸ (pair_mem K.pair K.zero (numeral K (a+1)) (numeral K (a+1))).2 (Or.inr rfl))
      exact num_inj K (hh.resolve_left (num_ne_zero K a))

noncomputable def full (a : M) := Classical.choose (K.power a)
theorem full_spec (a : M) : IsPowerSet E (full K a) a := Classical.choose_spec (K.power a)

noncomputable def swapEmpty (e x : M) : M := by classical exact if x = K.zero then e else x
theorem def_swap (e : M) : DefMap E (swapEmpty K e) := by
  apply def_congr (def_or (def_and (def_eq (.var 0) (.constant K.zero)) (def_eq (.constant e) (.var 1)))
    (def_and (def_not (def_eq (.var 0) (.constant K.zero))) (def_eq (.var 0) (.var 1))))
  intro v
  classical
  by_cases h : v 0 = K.zero <;> simp [Atom.eval,swapEmpty,h]

noncomputable def tiers (p0 : M) : ℕ → M
  | 0 => p0
  | 1 => full K p0
  | n+2 => img K (swapEmpty K (marker K (n+1))) (def_swap K _) (full K (tiers p0 (n+1)))

theorem tier_succ (p0 : M) (n : ℕ) (y : M) :
    E y (tiers K p0 (n+2)) ↔
      ((∀ x, E x y → E x (tiers K p0 (n+1))) ∧ y ≠ K.zero) ∨ y = marker K (n+1) := by
  classical
  rw [tiers,img_mem K]
  constructor
  · rintro ⟨x,hx,he⟩
    by_cases h : x = K.zero
    · exact Or.inr (by simpa [swapEmpty,h] using he.symm)
    · have hxy : x = y := by simpa [swapEmpty,h] using he
      rw [← hxy]
      exact Or.inl ⟨(full_spec K _ _).1 hx,h⟩
  · rintro (⟨hy,hn⟩|rfl)
    · exact ⟨y,(full_spec K _ _).2 hy,by simp [swapEmpty,hn]⟩
    · exact ⟨K.zero,(full_spec K _ _).2 (fun x hx => False.elim (K.zero_spec x hx)),by simp [swapEmpty]⟩

theorem tier_nozero (p0 : M) (n : ℕ) : ¬ E K.zero (tiers K p0 (n+2)) := by
  rw [tier_succ K]
  exact fun h => h.elim (fun hh => hh.2 rfl) (fun hh => marker_ne_zero K n hh.symm)

-- A is chosen as a singleton image, so the base consists of {0,{{x}}}.
noncomputable def A (a : M) := img K (sing K.pair) (def_sing K) a
noncomputable def p0 (a : M) := img K (tag K) (def_tag K) (A K a)
theorem base_shape {a y : M} (hy : E y (p0 K a)) :
    ∃ x, E x a ∧ y = tag K (sing K.pair x) := by
  obtain ⟨z,hz,rfl⟩ := (img_mem K _ _ _ _).1 hy
  obtain ⟨x,hx,rfl⟩ := (img_mem K _ _ _ _).1 hz
  exact ⟨x,hx,rfl⟩
theorem base_haszero {a y : M} (hy : E y (p0 K a)) : E K.zero y := by
  obtain ⟨x,hx,rfl⟩ := base_shape K hy
  exact (pair_mem K.pair _ _ _).2 (Or.inl rfl)
theorem base_nozero (a : M) : ¬ E K.zero (p0 K a) :=
  fun h => K.zero_spec _ (base_haszero K h)
theorem base_nosingle (a x : M) : ¬ E (sing K.pair x) (p0 K a) := by
  intro h
  obtain ⟨z,hz,he⟩ := base_shape K h
  have h0 : K.zero = x := (sing_mem K.pair x _).1 (base_haszero K h)
  have h1 : sing K.pair (sing K.pair z) = x :=
    (sing_mem K.pair x _).1 (he ▸ (pair_mem K.pair _ _ _).2 (Or.inr rfl))
  exact sing_ne_zero K _ (h1.trans h0.symm)

theorem base_nomarker (a n : ℕ) (b : M) : ¬ E (marker K (n+1)) (p0 K b) := by
  intro h
  obtain ⟨x,hx,he⟩ := base_shape K h
  change pair K.pair K.zero (numeral K (n+1)) = pair K.pair K.zero (sing K.pair (sing K.pair x)) at he
  have hh : sing K.pair (sing K.pair x) = K.zero ∨ sing K.pair (sing K.pair x) = numeral K (n+1) :=
    (pair_mem K.pair _ _ _).1 (he.symm ▸ (pair_mem K.pair _ _ _).2 (Or.inr rfl))
  rcases hh with hh|hh
  · exact sing_ne_zero K _ hh
  · exact sing_ne_zero K x ((sing_mem K.pair _ _).1 (hh.symm ▸ num_pos K n)).symm

theorem one_nonum (a : M) (n : ℕ) : ¬ E (numeral K (n+1)) (tiers K (p0 K a) 1) :=
  fun h => base_nozero K a ((full_spec K _ _).1 h _ (num_pos K n))

theorem marker_not_full (a : M) (n : ℕ) :
    ¬ E (marker K (n+1)) (full K (tiers K (p0 K a) (n+1))) := by
  intro h
  cases n with
  | zero =>
    exact one_nonum K a 0 ((full_spec K _ _).1 h _ ((pair_mem K.pair _ _ _).2 (Or.inr rfl)))
  | succ n =>
    exact tier_nozero K _ n ((full_spec K _ _).1 h _ (marker_pos K (n+1)))

theorem no_marker_as_subset (a : M) (n m : ℕ) :
    ¬ (∀ x, E x (marker K (m+1)) → E x (tiers K (p0 K a) n)) := by
  intro h
  cases n with
  | zero => exact base_nozero K a (h _ (marker_pos K m))
  | succ n =>
    cases n with
    | zero => exact one_nonum K a m (h _ ((pair_mem K.pair _ _ _).2 (Or.inr rfl)))
    | succ n => exact tier_nozero K _ n (h _ (marker_pos K m))

theorem base_disjoint (a : M) (n : ℕ) :
    ∀ y, E y (p0 K a) → ¬ E y (tiers K (p0 K a) (n+1)) := by
  intro y hy hh
  cases n with
  | zero => exact base_nozero K a ((full_spec K _ _).1 hh _ (base_haszero K hy))
  | succ n =>
    rcases (tier_succ K _ n _).1 hh with ⟨hsub,hn⟩|he
    · cases n with
      | zero =>
        obtain ⟨x,hx,rfl⟩ := base_shape K hy
        have hs := hsub _ ((pair_mem K.pair _ _ _).2 (Or.inr rfl))
        exact base_nosingle K a x ((full_spec K _ _).1 hs _ ((sing_mem K.pair _ _).2 rfl))
      | succ n => exact tier_nozero K _ n (hsub _ (base_haszero K hy))
    · exact base_nomarker K 0 n a (he ▸ hy)

theorem disjoint (a : M) (i j : ℕ) (hij : i < j) :
    ∀ y, E y (tiers K (p0 K a) i) → ¬ E y (tiers K (p0 K a) j) := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    intro y hy hz
    cases i with
    | zero => exact base_disjoint K a j y hy hz
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rcases (tier_succ K _ j _).1 hz with ⟨hzs,hzn⟩|hze
        · have hn : ∃ x, E x y := by
            by_contra h
            apply hzn
            exact K.ext _ _ (fun x => iff_of_false (fun hx => h ⟨x,hx⟩) (K.zero_spec x))
          obtain ⟨x,hx⟩ := hn
          cases i with
          | zero => exact ih 0 (by omega) x ((full_spec K _ _).1 hy x hx) (hzs x hx)
          | succ i =>
            rcases (tier_succ K _ i _).1 hy with ⟨hys,_⟩|hye
            · exact ih (i+1) (by omega) x (hys x hx) (hzs x hx)
            · exact no_marker_as_subset K a (j+1) i (hye ▸ hzs)
        · cases i with
          | zero => exact no_marker_as_subset K a 0 j (hze ▸ (full_spec K _ _).1 hy)
          | succ i =>
            rcases (tier_succ K _ i _).1 hy with ⟨hys,_⟩|hye
            · exact no_marker_as_subset K a (i+1) j (hze ▸ hys)
            · have he := marker_inj K (hye.symm.trans hze)
              omega

noncomputable def recodeZero (a : M) : InternalBijection E a (p0 K a) :=
  (imgBij K _ _ a (fun x y _ _ h => sing_injective K.pair h)).trans
    (imgBij K _ _ (A K a) (fun x y _ _ h => tag_inj K h))

noncomputable def swapBij (a n : ℕ) (b : M) :
    InternalBijection E (full K (tiers K (p0 K b) (n+1))) (tiers K (p0 K b) (n+2)) := by
  classical
  apply imgBij K
  intro x y hx hy h
  by_cases h0 : x = K.zero <;> by_cases h1 : y = K.zero
  · exact h0.trans h1.symm
  · have he : marker K (n+1) = y := by simpa [swapEmpty,h0,h1] using h
    exact False.elim (marker_not_full K b n (he.symm ▸ hy))
  · have he : x = marker K (n+1) := by simpa [swapEmpty,h0,h1] using h
    exact False.elim (marker_not_full K b n (he ▸ hx))
  · simpa [swapEmpty,h0,h1] using h

variable (H : WeakBoffa.Ascending E)
noncomputable def recodes : (n : ℕ) → InternalBijection E (H.B n) (tiers K (p0 K (H.B 0)) n)
  | 0 => recodeZero K _
  | 1 => WeakBoffa.powerLift K.ext K.sep (H.power 0) (full_spec K _) (recodes 0)
  | n+2 => (WeakBoffa.powerLift K.ext K.sep (H.power (n+1)) (full_spec K _) (recodes (n+1))).trans (swapBij K 0 n _)

theorem recodes_mem (n : ℕ) (x : H.Carrier n) (y : H.Carrier (n+1)) :
    (E ((recodes K H n).equiv x).val ((recodes K H (n+1)).equiv y).val ∧
      ((recodes K H (n+1)).equiv y).val ≠ marker K n) ↔ E x.val y.val := by
  cases n with
  | zero =>
    have hm := WeakBoffa.powerLift_mem K.ext K.sep (H.power 0) (full_spec K _) (recodes K H 0) y x
    exact ⟨fun h => hm.mp h.1,fun h => ⟨hm.mpr h,fun hz => K.zero_spec _ (hz ▸ hm.mpr h)⟩⟩
  | succ n =>
    let L := WeakBoffa.powerLift K.ext K.sep (H.power (n+1)) (full_spec K _) (recodes K H (n+1))
    let z := L.equiv y
    have hm : E ((recodes K H (n+1)).equiv x).val z.val ↔ E x.val y.val :=
      WeakBoffa.powerLift_mem K.ext K.sep (H.power (n+1)) (full_spec K _) (recodes K H (n+1)) y x
    change (E ((recodes K H (n+1)).equiv x).val (swapEmpty K (marker K (n+1)) z.val) ∧
      swapEmpty K (marker K (n+1)) z.val ≠ marker K (n+1)) ↔ _
    classical
    by_cases hz : z.val = K.zero
    · simp [swapEmpty,hz]
      exact fun h => K.zero_spec _ (hz ▸ hm.mpr h)
    · have hne : z.val ≠ marker K (n+1) := fun h => marker_not_full K _ n (h ▸ z.property)
      simpa [swapEmpty,hz,hne] using hm

noncomputable def steps (n : ℕ) :
    {x // E x (tiers K (p0 K (H.B 0)) n)} ≃ {x // E x (tiers K (p0 K (H.B 0)) (n+1))} :=
  (recodes K H n).equiv.symm.trans ((H.step n).trans (recodes K H (n+1)).equiv)

theorem steps_coherent (n : ℕ) (x : {x // E x (tiers K (p0 K (H.B 0)) n)})
    (y : {y // E y (tiers K (p0 K (H.B 0)) (n+1))}) :
    (E (steps K H n x).val (steps K H (n+1) y).val ∧
      (steps K H (n+1) y).val ≠ marker K (n+1)) ↔
    (E x.val y.val ∧ y.val ≠ marker K n) := by
  obtain ⟨x,rfl⟩ := (recodes K H n).equiv.surjective x
  obtain ⟨y,rfl⟩ := (recodes K H (n+1)).equiv.surjective y
  simp only [steps,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact (recodes_mem K H (n+1) (H.step n x) (H.step (n+1) y)).trans
    ((H.coherent n x y).trans (recodes_mem K H n x y).symm)

noncomputable def singleF (x : M) : M := by
  classical
  if h : ∃ n, E x (tiers K (p0 K (H.B 0)) n) then
    exact (steps K H (Classical.choose h) ⟨x,Classical.choose_spec h⟩).val
  else exact x

theorem singleF_step (n : ℕ) (x : {x // E x (tiers K (p0 K (H.B 0)) n)}) :
    singleF K H x.val = (steps K H n x).val := by
  classical
  unfold singleF
  let h : ∃ n, E x.val (tiers K (p0 K (H.B 0)) n) := ⟨n,x.property⟩
  rw [dif_pos h]
  have he : Classical.choose h = n := by
    rcases lt_trichotomy (Classical.choose h) n with hh|hh|hh
    · exact False.elim (disjoint K _ _ _ hh _ (Classical.choose_spec h) x.property)
    · exact hh
    · exact False.elim (disjoint K _ _ _ hh _ x.property (Classical.choose_spec h))
  have aux (m : ℕ) (hm : E x.val (tiers K (p0 K (H.B 0)) m)) (hh : m = n) :
      (steps K H m ⟨x.val,hm⟩).val = (steps K H n x).val := by
    subst m
    rfl
  exact aux _ _ he
end StrictHomogeneity.Marked

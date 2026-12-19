import StrictHomogeneity.Syntax

namespace StrictHomogeneity

def Allowed (cap : Option ℤ) (t : ℤ) : Prop :=
  match cap with
  | none => True
  | some b => t < b

/-- Stratification, optionally with a strict upper bound on *every* binder. -/
def Typed (cap : Option ℤ) : {n : ℕ} → Fml Empty n → (Fin n → ℤ) → Prop
  | _, .bot, _ => True
  | _, .equal a b, ρ => a.level ρ = b.level ρ
  | _, .mem a b, ρ => b.level ρ = a.level ρ + 1
  | _, .imp φ ψ, ρ => Typed cap φ ρ ∧ Typed cap ψ ρ
  | _, .all φ, ρ => ∃ t, Allowed cap t ∧ Typed cap φ (Fin.snoc ρ t)

def Stratified (φ : Fml Empty 1) : Prop := ∃ ρ, Typed none φ ρ

/-- The strict convention requested by the user: ρ(y) < ρ(x) for every binder y. -/
def StrictPredicative (φ : Fml Empty 1) : Prop :=
  ∃ ρ, Typed (some (ρ 0)) φ ρ

theorem typed_mono {a b : Option ℤ} (hab : ∀ t, Allowed a t → Allowed b t)
    {n} {φ : Fml Empty n} {ρ} (h : Typed a φ ρ) : Typed b φ ρ := by
  induction φ with
  | bot => trivial
  | equal => exact h
  | mem => exact h
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | all _ ih => obtain ⟨t, ht, hφ⟩ := h; exact ⟨t, hab t ht, ih hφ⟩

theorem strictPredicative_stratified {φ : Fml Empty 1} (h : StrictPredicative φ) :
    Stratified φ := by
  obtain ⟨ρ, h⟩ := h
  exact ⟨ρ, typed_mono (b := none) (fun _ _ => trivial) h⟩

theorem typed_bound {n} {φ : Fml Empty n} {ρ} (h : Typed none φ ρ) :
    ∃ b : ℤ, Typed (some b) φ ρ := by
  induction φ with
  | bot => exact ⟨0, trivial⟩
  | equal => exact ⟨0, h⟩
  | mem => exact ⟨0, h⟩
  | imp _ _ ih₁ ih₂ =>
      obtain ⟨a, ha⟩ := ih₁ h.1
      obtain ⟨b, hb⟩ := ih₂ h.2
      refine ⟨max a b, ?_, ?_⟩
      · exact typed_mono (fun t ht => by simp [Allowed] at *; omega) ha
      · exact typed_mono (fun t ht => by simp [Allowed] at *; omega) hb
  | all _ ih =>
      obtain ⟨t, _, hφ⟩ := h
      obtain ⟨b, hb⟩ := ih hφ
      refine ⟨max (t + 1) b, t, ?_, ?_⟩
      · simp [Allowed]
      · exact typed_mono (fun s hs => by simp [Allowed] at *; omega) hb

@[simp] theorem level_shift (t : Atom Empty n) (ρ : Fin n → ℤ) (d : ℤ) :
    t.level (fun i => ρ i + d) = t.level ρ + d := by
  cases t with
  | var => rfl
  | constant c => exact Empty.elim c

theorem typed_shift {n} {φ : Fml Empty n} {ρ} {cap} (h : Typed cap φ ρ) (d : ℤ) :
    Typed (cap.map (· + d)) φ (fun i => ρ i + d) := by
  induction φ with
  | bot => trivial
  | equal => simpa [Typed] using h
  | mem => simp [Typed] at *; omega
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | all _ ih =>
      obtain ⟨t, ht, hφ⟩ := h
      refine ⟨t + d, ?_, ?_⟩
      · cases cap with
        | none => trivial
        | some b => simp [Allowed] at *; omega
      · have heq : (fun i => Fin.snoc (α := fun _ => ℤ) ρ t i + d) =
            Fin.snoc (α := fun _ => ℤ) (fun i => ρ i + d) (t + d) := by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        simpa only [heq] using ih hφ

theorem stratified_normalized {φ : Fml Empty 1} (h : Stratified φ) :
    Typed none φ (fun _ => 0) := by
  obtain ⟨ρ, hρ⟩ := h
  have h := typed_shift hρ (-(ρ 0))
  have heq : (fun i => ρ i + -(ρ 0)) = (fun _ : Fin 1 => (0 : ℤ)) := by
    funext i
    have : i = 0 := Subsingleton.elim _ _
    simp [this]
  simpa [heq] using h

theorem typed_rename {n} {φ : Fml Empty n} {ρ : Fin n → ℤ} {cap}
    (h : Typed cap φ ρ) : ∀ {m} (f : Fin n → Fin m) (τ : Fin m → ℤ),
    (∀ i, τ (f i) = ρ i) → Typed cap (φ.rename f) τ := by
  induction φ with
  | bot => intros; trivial
  | equal a b =>
      intro m f τ hf
      have heq : τ ∘ f = ρ := funext hf
      simpa [Typed, Fml.rename, heq] using h
  | mem a b =>
      intro m f τ hf
      have heq : τ ∘ f = ρ := funext hf
      simpa [Typed, Fml.rename, heq] using h
  | imp _ _ ih₁ ih₂ =>
      intro m f τ hf
      exact ⟨ih₁ h.1 f τ hf, ih₂ h.2 f τ hf⟩
  | all _ ih =>
      intro m f τ hf
      obtain ⟨t, ht, hφ⟩ := h
      refine ⟨t, ht, ih hφ (extend f) (Fin.snoc τ t) ?_⟩
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hf]

namespace Fml

theorem typed_neg {φ : Fml Empty n} {ρ cap} (h : Typed cap φ ρ) :
    Typed cap (neg φ) ρ := ⟨h, trivial⟩

theorem typed_conj {φ ψ : Fml Empty n} {ρ cap}
    (hφ : Typed cap φ ρ) (hψ : Typed cap ψ ρ) : Typed cap (conj φ ψ) ρ :=
  typed_neg ⟨hφ, typed_neg hψ⟩

theorem typed_iff' {φ ψ : Fml Empty n} {ρ cap}
    (hφ : Typed cap φ ρ) (hψ : Typed cap ψ ρ) : Typed cap (iff' φ ψ) ρ :=
  typed_conj ⟨hφ, hψ⟩ ⟨hψ, hφ⟩

theorem typed_ex {φ : Fml Empty (n + 1)} {ρ cap t}
    (ht : Allowed cap t) (hφ : Typed cap φ (Fin.snoc ρ t)) :
    Typed cap (ex φ) ρ := typed_neg ⟨t, ht, typed_neg hφ⟩

/-- The pure-language graph of union, with no function symbol for union. -/
def unionGraph (out inp : Fin n) : Fml Empty n :=
  .all (iff' (.mem (.var (Fin.last n)) (.var out.castSucc))
    (ex (conj
      (.mem (.var (Fin.last (n + 1))) (.var inp.castSucc.castSucc))
      (.mem (.var (Fin.last n).castSucc) (.var (Fin.last (n + 1)))))))

/-- A finite iterated-union graph. Its intermediate objects are explicitly quantified. -/
def unions : {n : ℕ} → (k : ℕ) → (out inp : Fin n) → Fml Empty n
  | _, 0, out, inp => .equal (.var out) (.var inp)
  | n, k + 1, out, inp => ex (conj
      (unionGraph (Fin.last n) inp.castSucc)
      (unions k out.castSucc (Fin.last n)))

theorem typed_unionGraph {out inp : Fin n} {ρ : Fin n → ℤ} {b : ℤ}
    (hrel : ρ inp = ρ out + 1) (hcap : ρ out < b) :
    Typed (some b) (unionGraph out inp) ρ := by
  refine ⟨ρ out - 1, ?_, typed_iff' ?_ ?_⟩
  · simp [Allowed]; omega
  · simp [Typed]
  · apply typed_ex (t := ρ out)
    · exact hcap
    · apply typed_conj
      · simpa [Typed] using hrel
      · simp [Typed]

theorem typed_unions (k : ℕ) : ∀ {n} (out inp : Fin n) (ρ : Fin n → ℤ) (b : ℤ),
    ρ inp = ρ out + (k : ℤ) → ρ inp ≤ b →
    Typed (some b) (unions k out inp) ρ := by
  induction k with
  | zero => intro n out inp ρ b h _; simpa [unions, Typed] using h.symm
  | succ k ih =>
      intro n out inp ρ b h hb
      apply typed_ex (t := ρ inp - 1)
      · simp [Allowed]; omega
      · apply typed_conj
        · apply typed_unionGraph
          · simp
          · simp only [Fin.snoc_last]
            omega
        · apply ih
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]
            push_cast at h
            omega
          · simp only [Fin.snoc_last]
            omega

/-- The translated formula has the sole free variable z at index 0; x is bound. -/
def lift (φ : Fml Empty 1) (k : ℕ) : Fml Empty 1 :=
  ex (conj (unions k (Fin.last 1) (Fin.castSucc 0))
    (φ.rename (fun _ => Fin.last 1)))

theorem exists_strict_lift {φ : Fml Empty 1} (hφ : Stratified φ) :
    ∃ k : ℕ, 0 < k ∧ StrictPredicative (lift φ k) := by
  obtain ⟨b, hb⟩ := typed_bound (stratified_normalized hφ)
  let k := b.toNat + 1
  have hk : b < (k : ℤ) := by dsimp [k]; omega
  have hk0 : (0 : ℤ) < k := by dsimp [k]; omega
  refine ⟨k, by dsimp [k]; omega, (fun _ => (k : ℤ)), ?_⟩
  apply typed_ex (t := 0)
  · exact hk0
  · apply typed_conj
    · apply typed_unions <;> simp [Fin.snoc]
    · have hb' : Typed (some (k : ℤ)) φ (fun _ => 0) :=
        typed_mono (fun t ht => by simp [Allowed] at *; omega) hb
      exact typed_rename hb' _ _ (by intro i; simp [Fin.snoc])

end Fml

end StrictHomogeneity

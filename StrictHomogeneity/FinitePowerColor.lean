import StrictHomogeneity.InternalPowers

namespace StrictHomogeneity
namespace Untagged
open DefinableMaps
variable {M : Type} {E : M → M → Prop}
namespace ZFKit
variable (K : ZFKit E) [Nonempty M]

def PowerEdge (x y : M) : Prop := ∃ p, IsPowerSet E p x ∧ Equinumerous K.pair p y

theorem def_powerEdge {n} (a b : Atom M n) :
    Def E (fun v => K.PowerEdge (a.eval id v) (b.eval id v)) := by
  apply def_congr (def_ex (def_and (K.def_power (a.rename Fin.castSucc) (.var (Fin.last n)))
    (K.def_equino (.var (Fin.last n)) (b.rename Fin.castSucc))))
  intro v
  have hv (x : M) : Fin.snoc v x ∘ Fin.castSucc = v := by funext i; simp
  simp [PowerEdge,Atom.eval_rename,hv,show ∀ x : M, (Atom.var (Fin.last n) : Atom M (n+1)).eval id (Fin.snoc v x) = x from fun x => by simp [Atom.eval]]

namespace NatDomain
variable {K} (N : NatDomain K) [Nonempty M]

theorem edge_strict {x y : M} (hx : E x N.w) (hy : E y N.w) (h : K.PowerEdge x y) : E x y := by
  obtain ⟨p,hp,heq⟩ := h
  obtain ⟨f⟩ := (K.equino_iff _ _).1 heq
  rcases N.trichotomy hx hy with rfl|hxy|hyx
  · exact False.elim (K.cantor_no_inj hp (InternalInjection.ofBijection f))
  · exact hxy
  · have hsub : ∀ z, E z y → E z x := fun z hz => N.transitive_nat hx _ _ hyx hz
    exact False.elim (K.cantor_no_inj hp ((InternalInjection.ofBijection f).trans (InternalInjection.inclusion hsub)))

theorem edge_unique {x y z : M} (hx : E x N.w) (hy : E y N.w) (hz : E z N.w)
    (h1 : K.PowerEdge x z) (h2 : K.PowerEdge y z) : x = y := by
  have aux (u v : M) (hu : E u N.w) (hv : E v N.w) (huv : E u v)
      (h1 : K.PowerEdge u z) (h2 : K.PowerEdge v z) : False := by
    obtain ⟨p,hp,hp'⟩ := h1
    obtain ⟨q,hq,hq'⟩ := h2
    obtain ⟨ep⟩ := (K.equino_iff _ _).1 hp'
    obtain ⟨eq⟩ := (K.equino_iff _ _).1 hq'
    let i : InternalInjection E u v := InternalInjection.inclusion (fun w hw => N.transitive_nat hv _ _ huv hw)
    have him : ∀ w, ¬ i.rel w u := by
      rintro w ⟨hw,hh⟩
      change w = u at hh
      exact K.no_self u (hh ▸ hw)
    let g := K.power_inj hp hq i
    have hmiss := K.power_inj_missing hp hq i u huv him
    let h := ((InternalInjection.ofBijection ep.symm).trans g).trans (InternalInjection.ofBijection eq)
    have hs := N.finite_inj_surj hz h
    apply hmiss
    intro y
    obtain ⟨x,hx⟩ := hs (eq.equiv y)
    refine ⟨ep.equiv.symm x,?_⟩
    exact eq.equiv.injective hx
  rcases N.trichotomy hx hy with h|h|h
  · exact h
  · exact False.elim (aux x y hx hy h h1 h2)
  · exact False.elim (aux y x hy hx h h2 h1)

end NatDomain

/-- A two-coloring of the graph of finite power-cardinal steps on an
initial segment: a vertex is colored true iff it has a false predecessor. -/
def ColorOK (n s : M) : Prop :=
  (∀ x, E x s → E x n) ∧
  ∀ x, E x n → (E x s ↔ ∃ y, E y x ∧ K.PowerEdge y x ∧ ¬ E y s)

def Color (n : M) : Prop := ∃ s, K.ColorOK (K.succ n) s ∧ E n s

theorem def_colorOK {n} (a b : Atom M n) :
    Def E (fun v => K.ColorOK (a.eval id v) (b.eval id v)) := by
  apply def_congr (def_and
    (def_all (def_imp (def_mem (.var (Fin.last n)) (b.rename Fin.castSucc))
      (def_mem (.var (Fin.last n)) (a.rename Fin.castSucc))))
    (def_all (def_imp (def_mem (.var (Fin.last n)) (a.rename Fin.castSucc))
      (def_iff (def_mem (.var (Fin.last n)) (b.rename Fin.castSucc))
        (def_ex (def_and (def_mem (.var (Fin.last (n+1))) (.var (Fin.last n).castSucc))
          (def_and (K.def_powerEdge (.var (Fin.last (n+1))) (.var (Fin.last n).castSucc))
            (def_not (def_mem (.var (Fin.last (n+1))) ((b.rename Fin.castSucc).rename Fin.castSucc))))))))))
  intro v
  have hv (x : M) : Fin.snoc v x ∘ Fin.castSucc = v := by funext i; simp
  have hv2 (x y : M) : (Fin.snoc (Fin.snoc v x) y ∘ Fin.castSucc) ∘ Fin.castSucc = v := by funext i; simp
  simp only [ColorOK,Atom.eval_rename,hv,hv2]
  simp only [show ∀ x : M, (Atom.var (Fin.last n) : Atom M (n+1)).eval id (Fin.snoc v x) = x from fun x => by simp [Atom.eval],
    show ∀ x y : M, (Atom.var (Fin.last n).castSucc : Atom M (n+2)).eval id (Fin.snoc (Fin.snoc v x) y) = x from fun x y => by simp [Atom.eval],
    show ∀ x y : M, (Atom.var (Fin.last (n+1)) : Atom M (n+2)).eval id (Fin.snoc (Fin.snoc v x) y) = y from fun x y => by simp [Atom.eval]]

namespace NatDomain
variable {K} (N : NatDomain K) [Nonempty M]

theorem coloring_exists {n : M} (hn : E n N.w) : ∃ s, K.ColorOK n s := by
  classical
  apply N.induction (p := fun n => ∃ s, K.ColorOK n s) _ _ _ n hn
  · apply def_congr (def_ex (K.def_colorOK (.var 0) (.var 1)))
    intro v
    rfl
  · exact ⟨K.zero,fun x hx => hx,fun x hx => False.elim (K.zero_spec x hx)⟩
  · intro n hn ⟨s,hs⟩
    let r := ∃ y, E y n ∧ K.PowerEdge y n ∧ ¬ E y s
    let t := if r then K.adj s n else s
    have hmem (x : M) : E x t ↔ E x s ∨ (x = n ∧ r) := by
      by_cases h : r <;> simp [t,h,K.adj_mem]
    have hsame (x : M) (hx : E x n) : E x t ↔ E x s := by
      rw [hmem]
      have hne : x ≠ n := fun h => K.no_self n (h ▸ hx)
      simp [hne]
    have hnew : E n t ↔ r := by
      rw [hmem]
      simp [show ¬ E n s from fun h => K.no_self n (hs.1 _ h)]
    refine ⟨t,?_,?_⟩
    · intro x hx
      apply (K.succ_mem _ _).2
      rcases (hmem _).1 hx with hh|⟨hh,_⟩
      · exact Or.inl (hs.1 _ hh)
      · exact Or.inr hh
    · intro x hx
      rcases (K.succ_mem _ _).1 hx with hx|rfl
      · rw [hsame _ hx,hs.2 _ hx]
        exact exists_congr (fun y => and_congr_right (fun hy =>
          and_congr_right (fun _ => not_congr (hsame _ (N.transitive_nat hn _ _ hx hy)).symm)))
      · rw [hnew]
        exact exists_congr (fun y => and_congr_right (fun hy =>
          and_congr_right (fun _ => not_congr (hsame _ hy).symm)))

theorem coloring_agrees {n m s t : M} (hn : E n N.w) (hm : E m N.w)
    (hs : K.ColorOK n s) (ht : K.ColorOK m t) :
    ∀ x, E x n → E x m → (E x s ↔ E x t) := by
  classical
  have hd : Def E (fun v : Fin 1 → M => E (v 0) m ∧ ¬ (E (v 0) s ↔ E (v 0) t)) :=
    def_and (def_mem (.var 0) (.constant m))
      (def_not (def_iff (def_mem (.var 0) (.constant s)) (def_mem (.var 0) (.constant t))))
  obtain ⟨d,hd'⟩ := separate_def K.sep (p := fun x => E x m ∧ ¬ (E x s ↔ E x t)) hd n
  intro x hxn hxm
  by_contra hh
  obtain ⟨z,hz,hmin⟩ := K.foundation d ⟨x,(hd' _).2 ⟨hxn,hxm,hh⟩⟩
  obtain ⟨hzn,hzm,hdiff⟩ := (hd' _).1 hz
  apply hdiff
  rw [hs.2 _ hzn,ht.2 _ hzm]
  apply exists_congr
  intro y
  apply and_congr_right
  intro hy
  apply and_congr_right
  intro _
  apply not_congr
  by_contra hh
  exact hmin y hy ((hd' _).2 ⟨N.transitive_nat hn _ _ hzn hy,N.transitive_nat hm _ _ hzm hy,hh⟩)

theorem color_in_prefix {n m s : M} (hn : E n N.w) (hm : E m N.w)
    (hmem : E n m) (hs : K.ColorOK m s) : K.Color n ↔ E n s := by
  constructor
  · rintro ⟨t,ht,hnt⟩
    exact (N.coloring_agrees (N.succ_closed hn) hm ht hs n ((K.succ_mem _ _).2 (Or.inr rfl)) hmem).1 hnt
  · intro hns
    obtain ⟨t,ht⟩ := N.coloring_exists (N.succ_closed hn)
    exact ⟨t,ht,(N.coloring_agrees (N.succ_closed hn) hm ht hs n ((K.succ_mem _ _).2 (Or.inr rfl)) hmem).2 hns⟩

theorem color_flips {n m : M} (hn : E n N.w) (hm : E m N.w) (h : K.PowerEdge n m) :
    K.Color m ↔ ¬ K.Color n := by
  have hnm := N.edge_strict hn hm h
  obtain ⟨s,hs⟩ := N.coloring_exists (N.succ_closed hm)
  have hms := N.color_in_prefix hm (N.succ_closed hm) ((K.succ_mem _ _).2 (Or.inr rfl)) hs
  have hns := N.color_in_prefix hn (N.succ_closed hm) ((K.succ_mem _ _).2 (Or.inl hnm)) hs
  rw [hms,hns,hs.2 _ ((K.succ_mem _ _).2 (Or.inr rfl))]
  constructor
  · rintro ⟨y,hy,he,hnys⟩
    have hh := N.edge_unique (N.members_nat hm _ hy) hn hm he h
    exact hh ▸ hnys
  · intro hn
    exact ⟨n,hnm,h,hn⟩

end NatDomain
end ZFKit
end Untagged
end StrictHomogeneity

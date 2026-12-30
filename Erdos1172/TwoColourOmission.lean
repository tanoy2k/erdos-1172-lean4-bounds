import Erdos1172.BHTFiniteColours

/-! # Omitting several colours at once (Erdős #1172, thread B, iteration 9)

* `finite_omission`: `κ = q⁺ = 2 ^ q`, `2 ^ κ = κ⁺`, palette of size `≤ q`, `Bd` finite. If no colour
  of `Bd` has a homogeneous set of type `κ + 2`, some set of type `κ ^ (ω + 2)` omits all of `Bd`.
* `arrow3_iff_omission`: `λ → (ρ, β, β)²` is the omission principle for two designated colours.
* `omega_three_arrow3`: GCH gives `ω₃ → (ω₂ ^ (ω + 2), ω₂ + 2, ω₂ + 2)²`.

Known: Baumgartner–Hajnal–Todorčević 1993, Theorem 4.1 (stronger, in ZFC). The countable relation
`ω₃ → (ω₂ + 2)²_ω` is a different statement and is not decided here. -/

open Cardinal Ordinal Set Order
universe u v
namespace BHTTree
open OrdinalPartition

section Main

theorem small_functions {q : Cardinal.{u}} {E C : Type u} (hE : #E < succ q) (hC : #C ≤ q)
    (hq : ℵ₀ ≤ q) : #(E → C) ≤ 2 ^ q := by
  rw [← power_def]
  calc #C ^ #E ≤ (2 ^ q) ^ #E := power_le_power_right (hC.trans (cantor q).le)
    _ ≤ (2 ^ q) ^ q := power_le_power_left (by
        exact (aleph0_pos.trans_le (hq.trans (cantor q).le)).ne') (lt_succ_iff.1 hE)
    _ = 2 ^ q := by rw [← power_mul, mul_eq_self hq]

/-- **Finite simultaneous omission.** By induction on the number of forbidden colours, so the
finite balanced theorem is not used. -/
theorem finite_omission {q : Cardinal.{u}} (hq : ℵ₀ ≤ q) (h1 : (2 : Cardinal.{u}) ^ q = succ q)
    (h2 : (2 : Cardinal.{u}) ^ succ q = succ (succ q)) {C : Type u} (hC : #C ≤ q) :
    ∀ (n : ℕ) (Bd : Set C), Bd.Finite → Bd.ncard = n →
      ∀ c : Sym2 (succ (succ q)).ord.ToType → C,
      (∀ i ∈ Bd, ¬ ∃ s, Homogeneous c i s ∧ typeLT s = (succ q).ord + 2) →
      ∃ s : Set (succ (succ q)).ord.ToType, typeLT s = (succ q).ord ^ (ω + 2 : Ordinal.{u}) ∧
        s.Pairwise fun x y => c s(x, y) ∉ Bd := by
  classical
  have hq1 : ℵ₀ ≤ succ q := hq.trans (le_succ q)
  have hkr : (succ q).IsRegular := isRegular_succ hq
  have := ManyTop.regularOrder (isRegular_succ hq1)
  have hV : #(succ (succ q)).ord.ToType = succ (succ q) := mk_ord_toType _
  have hKk : #(succ q).ord.ToType = succ q := mk_ord_toType _
  have hKt : typeLT (succ q).ord.ToType = (succ q).ord := type_toType _
  have hKi : ∀ j : (succ q).ord.ToType, #(Iio j) < succ q := fun j => by
    simpa using mk_Iio_lt j (by simp)
  have H : Setup (succ (succ q)).ord.ToType (succ q).ord.ToType (succ q) :=
    { hk := hq.trans_lt (lt_succ q)
      hKk := hKk
      hKi := hKi
      dir := fun s hs => by
        by_contra hcon
        push Not at hcon
        have h3 : IsCofinal s := fun j => by
          obtain ⟨i, hi, h⟩ := hcon j
          exact ⟨i, hi, h.le⟩
        have h4 := Order.cof_le h3
        rw [Ordinal.cof_toType, hkr.cof_ord] at h4
        exact absurd hs (not_lt.2 h4)
      hkV := by rw [hV]; exact lt_succ _
      hS := ExtensionTheorem.mk_small_subsets hq ((natCast_le_aleph0 (n := 2)).trans hq1) hV
        (by rw [← h1, ← power_mul, mul_eq_self hq])
      hI := fun b => lt_succ_iff.1 (by simpa using mk_Iio_lt b (by simp)) }
  have hT : #(Tree (succ (succ q)).ord.ToType (succ q).ord.ToType) ≤
      #(succ (succ q)).ord.ToType := by
    rw [hV]
    exact mk_tree (hq1.trans (le_succ _)) hV (by rw [hKk, ← h2, ← power_mul, mul_eq_self hq1])
  obtain ⟨idx⟩ := hT
  have hCV : #C < #(succ (succ q)).ord.ToType := by
    rw [hV]; exact (hC.trans (le_succ q)).trans_lt (lt_succ _)
  have h2c : (2 : Ordinal.{u}).card ≤ ℵ₀ := by simp
  have hcr : (succ q).ord + 2 ≤ (succ q).ord ^ (ω + 2 : Ordinal.{u}) := by
    have hw : ω ≤ (succ q).ord := by rw [← ord_aleph0]; exact ord_le_ord.2 hq1
    have h3 : (2 : Ordinal.{u}) ≤ (succ q).ord := by
      exact_mod_cast (natCast_lt_omega0 2).le.trans hw
    have h4 : 0 < (succ q).ord := omega0_pos.trans_le hw
    calc (succ q).ord + 2 ≤ (succ q).ord + (succ q).ord := by gcongr
      _ = (succ q).ord * 2 := by rw [← one_add_one_eq_two, mul_add, mul_one]
      _ ≤ (succ q).ord * (succ q).ord := by gcongr
      _ = (succ q).ord ^ (2 : Ordinal.{u}) := by
        rw [← one_add_one_eq_two, opow_add, opow_one]
      _ ≤ _ := opow_le_opow_right h4 le_add_self
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro Bd hBd hn c hno
  -- fewer forbidden colours can be omitted inside any stationary set
  have sub : ∀ S : Set (succ (succ q)).ord.ToType, IsStationary S → ∀ i ∈ Bd,
      ∃ s ⊆ S, typeLT s = (succ q).ord ^ (ω + 2 : Ordinal.{u}) ∧
        s.Pairwise fun x y => c s(x, y) ∉ Bd \ {i} := by
    intro S hS i hi
    have h3 : (succ (succ q)).ord ≤ typeLT S := by
      rw [ord_le, card_type]
      exact hV.ge.trans (mk_of_isStationary hS)
    obtain ⟨e⟩ := type_le_iff'.1 ((type_toType _).le.trans h3)
    have he : StrictMono fun x => (e x).1 := fun x y hxy => e.map_rel_iff.2 hxy
    have h4 : (Bd \ {i}).ncard < n := hn ▸ Set.ncard_lt_ncard
      ((Set.ssubset_iff_of_subset sdiff_subset).2 ⟨i, hi, fun h => h.2 rfl⟩) hBd
    obtain ⟨s, hs, hs'⟩ := ihn _ h4 (Bd \ {i}) (hBd.subset sdiff_subset) rfl
      (fun p => c (p.map fun x => (e x).1)) (by
        rintro j hj ⟨s, hs, ht⟩
        refine hno j hj.1 ⟨(fun x => (e x).1) '' s, ?_, ?_⟩
        · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
          exact hs hx hy fun h => hxy (by rw [h])
        · rw [← ht]
          exact ((he.strictMonoOn s).orderIso _ _).ordinalType_congr.symm)
    refine ⟨(fun x => (e x).1) '' s, ?_, ?_, ?_⟩
    · rintro _ ⟨x, -, rfl⟩; exact (e x).2
    · rw [← hs]
      exact ((he.strictMonoOn s).orderIso _ _).ordinalType_congr.symm
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      exact hs' hx hy fun h => hxy (by rw [h])
  -- a colour missing on a stationary set can be dropped
  by_cases hmiss : ∃ i ∈ Bd, ∃ S : Set (succ (succ q)).ord.ToType, IsStationary S ∧
      ∀ x ∈ S, ∀ y ∈ S, x < y → c s(x, y) ≠ i
  · obtain ⟨i, hi, S, hS, h3⟩ := hmiss
    obtain ⟨s, hs, h4, h5⟩ := sub S hS i hi
    refine ⟨s, h4, fun x hx y hy hxy h => h5 hx hy hxy ⟨h, ?_⟩⟩
    rcases lt_or_gt_of_ne hxy with h6 | h6
    · exact h3 x (hs hx) y (hs hy) h6
    · rw [Sym2.eq_swap]; exact h3 y (hs hy) x (hs hx) h6
  push Not at hmiss
  obtain ⟨X, hX, hX'⟩ := H.redC (col := fun x y => c s(x, y)) (idx := idx) hkr hKt
    (fun E hE => by
      rw [hV]
      exact (small_functions hE hC hq).trans_lt (h1 ▸ lt_succ _)) idx.injective hBd hCV
    (by
      -- a stationary set with all pairs in `Bd` contradicts the induction hypothesis
      intro S hS
      by_contra hcon
      push Not at hcon
      have hsym : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c s(x, y) ∈ Bd := fun x hx y hy hxy => by
        rcases lt_or_gt_of_ne hxy with h | h
        · exact hcon x hx y hy h
        · rw [Sym2.eq_swap]; exact hcon y hy x hx h
      have hi : ∃ i, i ∈ Bd := by
        obtain ⟨x, hx⟩ := hS.nonempty
        obtain ⟨y, hy, hxy⟩ := (H.large hS x).nonempty
        exact ⟨_, hcon x hx y hy hxy⟩
      obtain ⟨i, hi⟩ := hi
      obtain ⟨s, hs, h4, h5⟩ := sub S hS i hi
      obtain ⟨t, ht, h6⟩ := exists_subset_type_eq (hcr.trans h4.ge)
      refine hno i hi ⟨t, fun x hx y hy hxy => ?_, h6⟩
      by_contra h7
      exact h5 (ht hx) (ht hy) hxy ⟨hsym x (hs (ht hx)) y (hs (ht hy)) hxy, h7⟩)
    (fun i hi S hS => hmiss i hi S hS)
    (by
      rintro i hi ⟨p, b, b', hp, hpb, hbb, hB⟩
      have hm : StrictMono p := fun i j hij => (hp i j hij).1
      refine hno i hi (EndpointObstruction.endpoint_iff.2 ⟨range p, b, b', ⟨?_, ?_, ?_⟩, hbb, hB, ?_⟩)
      · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
        rcases lt_trichotomy x y with h | rfl | h
        · exact (hp x y h).2
        · exact absurd rfl hxy
        · change c s(p x, p y) = i
          rw [Sym2.eq_swap]; exact (hp y x h).2
      · exact (hm.orderIso _).ordinalType_congr.symm.trans hKt
      · rintro _ ⟨x, rfl⟩; exact ⟨(hpb x).1, (hpb x).2.1⟩
      · rintro _ ⟨x, rfl⟩; exact (hpb x).2.2)
  obtain ⟨T, hT, h3⟩ := exists_subset_type_eq hX
  refine ⟨T, h3, fun x hx y hy hxy => ?_⟩
  rcases lt_or_gt_of_ne hxy with h | h
  · exact hX' x (hT hx) y (hT hy) h
  · rw [Sym2.eq_swap]; exact hX' y (hT hy) x (hT hx) h

end Main

section Omission

inductive Three : Type v
  | red | blue | green

/-- `α → (ρ, β, γ)²`. -/
def Arrow3 (α ρ β γ : Ordinal.{u}) : Prop :=
  ∀ c : Sym2 α.ToType → Three.{v}, (∃ s, Homogeneous c .red s ∧ typeLT s = ρ) ∨
    (∃ s, Homogeneous c .blue s ∧ typeLT s = β) ∨ ∃ s, Homogeneous c .green s ∧ typeLT s = γ

/-- Two designated colours of any palette, without homogeneous sets of types `β` and `γ`, are
omitted together on a set of type `ρ`. -/
def Omission2 (α ρ β γ : Ordinal.{u}) : Prop :=
  ∀ (C : Type v) (c : Sym2 α.ToType → C) (a b : C), a ≠ b →
    (¬ ∃ s, Homogeneous c a s ∧ typeLT s = β) → (¬ ∃ s, Homogeneous c b s ∧ typeLT s = γ) →
    ∃ s : Set α.ToType, typeLT s = ρ ∧ s.Pairwise fun x y => c s(x, y) ≠ a ∧ c s(x, y) ≠ b

/-- The three-colour relation is exactly the two-colour omission principle. -/
theorem arrow3_iff_omission {α ρ β γ : Ordinal.{u}} :
    Arrow3.{u, v} α ρ β γ ↔ Omission2.{u, v} α ρ β γ := by
  classical
  constructor
  · intro h C c a b _ ha hb
    let f : C → Three.{v} := fun x => if x = a then .blue else if x = b then .green else .red
    have fb : ∀ x, f x = .blue → x = a := fun x hx => by
      by_contra h1
      by_cases h2 : x = b <;> simp [f, h1, h2] at hx
      exact h1 (h2.trans hx)
    have fg : ∀ x, f x = .green → x = b := fun x hx => by
      by_contra h2
      by_cases h1 : x = a <;> simp [f, h1, h2] at hx
    have fr : ∀ x, f x = .red → x ≠ a ∧ x ≠ b := fun x hx => by
      constructor <;> rintro rfl
      · simp [f] at hx
      · by_cases h1 : x = a <;> simp [f, h1] at hx
    rcases h fun p => f (c p) with ⟨s, hs, ht⟩ | ⟨s, hs, ht⟩ | ⟨s, hs, ht⟩
    · exact ⟨s, ht, fun x hx y hy hxy => fr _ (hs hx hy hxy)⟩
    · exact absurd ⟨s, fun x hx y hy hxy => fb _ (hs hx hy hxy), ht⟩ ha
    · exact absurd ⟨s, fun x hx y hy hxy => fg _ (hs hx hy hxy), ht⟩ hb
  · intro h c
    by_cases ha : ∃ s, Homogeneous c .blue s ∧ typeLT s = β
    · exact Or.inr (Or.inl ha)
    by_cases hb : ∃ s, Homogeneous c .green s ∧ typeLT s = γ
    · exact Or.inr (Or.inr hb)
    obtain ⟨s, ht, hs⟩ := h _ c .blue .green (by simp) ha hb
    refine Or.inl ⟨s, fun x hx y hy hxy => ?_, ht⟩
    have h1 := hs hx hy hxy
    rcases h2 : c s(x, y) with _ | _ | _
    · exact h2
    · exact absurd h2 h1.1
    · exact absurd h2 h1.2

theorem Arrow3.mono {α ρ ρ' β γ : Ordinal.{u}} (h : Arrow3.{u, v} α ρ β γ) (hρ : ρ' ≤ ρ) :
    Arrow3.{u, v} α ρ' β γ := fun c => by
  refine (h c).imp_left ?_
  rintro ⟨s, hs, ht⟩
  obtain ⟨t, h1, h2⟩ := exists_subset_type_eq (hρ.trans ht.ge)
  exact ⟨t, hs.subset h1, h2⟩

/-- A common homogeneous head of type `κ` of colour `i` below `s < t`. -/
def Available {V C : Type u} [LinearOrder V] [WellFoundedLT V] (c : Sym2 V → C) (κ : Ordinal.{u})
    (i : C) (s t : V) : Prop :=
  ∃ H, EndpointObstruction.Head c i H s κ ∧ ∀ x ∈ H, c s(x, t) = i

/-- **Matched endpoint.** The colour of a pair is never available below it. -/
theorem not_available {V C : Type u} [LinearOrder V] [WellFoundedLT V] {c : Sym2 V → C}
    {κ : Ordinal.{u}} {s t : V} (hst : s < t)
    (hno : ¬ ∃ X, Homogeneous c (c s(s, t)) X ∧ typeLT X = κ + 2) :
    ¬ Available c κ (c s(s, t)) s t := fun ⟨H, h1, h2⟩ =>
  hno (EndpointObstruction.endpoint_iff.2 ⟨H, s, t, h1, hst, rfl, h2⟩)

end Omission

section Instances

theorem gch_q1 (h : Cardinal.GCH) :
    (2 : Cardinal.{u}) ^ ℵ_ (1 : Ordinal.{u}) = succ (ℵ_ 1) ∧
    (2 : Cardinal.{u}) ^ succ (ℵ_ (1 : Ordinal.{u})) = succ (succ (ℵ_ 1)) := by
  have h2 : (2 : Cardinal.{u}) ^ ℵ_ (2 : Ordinal.{u}) = ℵ_ 3 := by
    have := two_power_aleph_nat.{u} h 2
    norm_num at this
    exact this
  rw [StationaryPattern.succ_one, StationaryPattern.succ_two]
  exact ⟨StationaryPattern.two_power_aleph_one h, h2⟩

/-- GCH, at most `ℵ₁` colours on `[ω₃]²`: finitely many colours without homogeneous `ω₂ + 2` are
omitted together on a set of type `ω₂ ^ (ω + 2)`. -/
theorem omega_three_finite (h : Cardinal.GCH) {C : Type u} (hC : #C ≤ ℵ_ 1)
    (c : Sym2 (ω_ (3 : Ordinal.{u})).ToType → C) {Bd : Set C} (hBd : Bd.Finite)
    (hno : ∀ i ∈ Bd, ¬ ∃ s, Homogeneous c i s ∧ typeLT s = ω_ (2 : Ordinal.{u}) + 2) :
    ∃ s : Set (ω_ (3 : Ordinal.{u})).ToType, typeLT s = ω_ 2 ^ (ω + 2 : Ordinal.{u}) ∧
      s.Pairwise fun x y => c s(x, y) ∉ Bd := by
  obtain ⟨h1, h2⟩ := gch_q1.{u} h
  have := finite_omission (aleph0_le_aleph 1) h1 h2 hC _ Bd hBd rfl
  rw [StationaryPattern.succ_one, StationaryPattern.succ_two, ord_aleph, ord_aleph] at this
  exact this c hno

/-- **GCH: `ω₃ → (ω₂ ^ (ω + 2), ω₂ + 2, ω₂ + 2)²`.** Known, BHT 1993, Theorem 4.1. -/
theorem omega_three_arrow3 (h : Cardinal.GCH) :
    Arrow3.{u, u} (ω_ 3) (ω_ 2 ^ (ω + 2 : Ordinal.{u})) (ω_ 2 + 2) (ω_ 2 + 2) := by
  intro c
  by_cases ha : ∃ s, Homogeneous c .blue s ∧ typeLT s = ω_ (2 : Ordinal.{u}) + 2
  · exact Or.inr (Or.inl ha)
  by_cases hb : ∃ s, Homogeneous c .green s ∧ typeLT s = ω_ (2 : Ordinal.{u}) + 2
  · exact Or.inr (Or.inr hb)
  have hF : Finite Three.{u} := Finite.of_injective
    (fun x : Three.{u} => (Three.rec 0 1 2 x : Fin 3)) (by
      rintro (_ | _ | _) (_ | _ | _) h <;> simp_all)
  obtain ⟨s, ht, hs⟩ := omega_three_finite h (mk_le_aleph0.trans (aleph0_le_aleph 1)) c
    (Bd := {.blue, .green}) (toFinite _) (by
      rintro i (rfl | rfl)
      · exact ha
      · exact hb)
  refine Or.inl ⟨s, fun x hx y hy hxy => ?_, ht⟩
  have h1 := hs hx hy hxy
  rcases h2 : c s(x, y) with _ | _ | _
  · exact h2
  · exact absurd (h2 ▸ Or.inl rfl) h1
  · exact absurd (h2 ▸ Or.inr rfl) h1

theorem omega_three_omission2 (h : Cardinal.GCH) :
    Omission2.{u, u} (ω_ 3) (ω_ 2 ^ (ω + 2 : Ordinal.{u})) (ω_ 2 + 2) (ω_ 2 + 2) :=
  arrow3_iff_omission.1 (omega_three_arrow3 h)

/-- GCH: `ω₃ → (ω₂ + 2)²` for every finite palette. Known, BHT 1993, Theorem 3.1. -/
theorem omega_three_finite_palette (h : Cardinal.GCH) {C : Type u} [Finite C]
    (c : Sym2 (ω_ (3 : Ordinal.{u})).ToType → C) :
    ∃ i s, Homogeneous c i s ∧ typeLT s = ω_ (2 : Ordinal.{u}) + 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨s, ht, hs⟩ := omega_three_finite h (mk_le_aleph0.trans (aleph0_le_aleph 1)) c
    (Bd := univ) (toFinite _) (fun i _ ⟨s, h1, h2⟩ => hcon i s h1 h2)
  have h1 : ω_ (2 : Ordinal.{u}) ≤ typeLT s := by
    rw [ht]
    exact left_le_opow _ (omega0_pos.trans_le le_self_add)
  have h3 := card_le_card h1
  rw [card_omega, card_type] at h3
  have h2 : Nontrivial s := Cardinal.one_lt_iff_nontrivial.1
    (one_lt_aleph0.trans_le ((aleph0_le_aleph 2).trans h3))
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := h2
  exact hs hx hy (fun h => hxy (Subtype.ext h)) trivial

end Instances
end BHTTree

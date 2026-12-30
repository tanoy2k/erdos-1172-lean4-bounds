import Erdos1172.OrdinalPartition
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# One extra endpoint after Erdős–Rado

For the relation `ω₃ → (ω₂ + 2)²_C` (`C` of size at most `ℵ₁`) this file proves a necessary
condition on counterexamples. It does not decide the relation.

`Head c i s y κ`: `s` is `i`-homogeneous of type `κ.ord`, and `y` lies above `s` and is joined
to all of `s` in colour `i`.
-/

open Cardinal Ordinal Set
universe u
namespace EndpointObstruction
open OrdinalPartition

variable {V C : Type u} [LinearOrder V] [WellFoundedLT V]

/-- Adding a point above `s` raises the type by one. -/
theorem type_insert_top {s : Set V} {y : V} (h : ∀ x ∈ s, x < y) :
    typeLT ↥(insert y s) = typeLT s + 1 := by
  let Y : ↥(insert y s) := ⟨y, mem_insert _ _⟩
  have hle : ∀ x : ↥(insert y s), x ≤ Y := by
    rintro ⟨x, rfl | hx⟩
    · exact le_rfl
    · exact (h x hx).le
  have e1 : typeLT s = typein (α := ↥(insert y s)) (· < ·) Y := by
    rw [← type_Iio_lt]
    let f : s → Iio Y := fun x => ⟨⟨x.1, mem_insert_of_mem _ x.2⟩, h x.1 x.2⟩
    have hf : StrictMono f := fun a b hab => hab
    have hs : Function.Surjective f := by
      rintro ⟨⟨x, rfl | hx⟩, hxy⟩
      · exact absurd hxy (lt_irrefl _)
      · exact ⟨⟨x, hx⟩, rfl⟩
    exact (hf.orderIsoOfSurjective _ hs).ordinalType_congr
  apply le_antisymm
  · rw [e1]
    by_contra! hlt
    obtain ⟨w, hw⟩ : ∃ w : ↥(insert y s), typein (α := ↥(insert y s)) (· < ·) w =
        typein (α := ↥(insert y s)) (· < ·) Y + 1 := ⟨enum _ ⟨_, hlt⟩, typein_enum _ hlt⟩
    have h3 := (typein_le_typein (α := ↥(insert y s)) (· < ·)).2 (not_lt.2 (hle w))
    rw [hw] at h3
    exact absurd h3 (not_le.2 (lt_add_one _))
  · rw [e1, ← Order.succ_eq_add_one, Order.succ_le_iff]
    exact typein_lt_type _ _

/-- A set of type `β + 1` is a set of type `β` with a point above it. -/
theorem exists_top {s : Set V} {β : Ordinal.{u}} (h : typeLT s = β + 1) :
    ∃ t y, s = insert y t ∧ (∀ x ∈ t, x < y) ∧ typeLT t = β := by
  have hβ : β < typeLT s := h ▸ lt_add_one β
  let Y : s := enum (α := s) (· < ·) ⟨β, hβ⟩
  have hY : typein (α := s) (· < ·) Y = β := typein_enum _ hβ
  have hle : ∀ x : s, x ≤ Y := fun x => by
    have h1 := typein_lt_type (α := s) (· < ·) x
    rw [h, Order.lt_add_one_iff, ← hY, typein_le_typein] at h1
    exact not_lt.1 h1
  have hs : s = insert Y.1 {x ∈ s | x < Y.1} := by
    ext x
    constructor
    · intro hx
      rcases (hle ⟨x, hx⟩).eq_or_lt with h1 | h1
      · exact Or.inl (congrArg Subtype.val h1)
      · exact Or.inr ⟨hx, h1⟩
    · rintro (rfl | hx)
      · exact Y.2
      · exact hx.1
  have ht : ∀ x ∈ {x ∈ s | x < Y.1}, x < Y.1 := fun x hx => hx.2
  refine ⟨_, _, hs, ht, ?_⟩
  have h1 := type_insert_top ht
  rw [← hs, h] at h1
  exact (add_left_injective_of_one h1).symm
where
  add_left_injective_of_one {a b : Ordinal.{u}} (h : a + 1 = b + 1) : a = b := by
    simpa using h

def Head (c : Sym2 V → C) (i : C) (s : Set V) (y : V) (β : Ordinal.{u}) : Prop :=
  Homogeneous c i s ∧ typeLT s = β ∧ ∀ x ∈ s, x < y ∧ c s(x, y) = i

omit [LinearOrder V] [WellFoundedLT V] in
theorem homogeneous_insert {c : Sym2 V → C} {i : C} {s : Set V} {y : V}
    (hs : Homogeneous c i s) (h : ∀ x ∈ s, c s(x, y) = i) : Homogeneous c i (insert y s) :=
  Set.Pairwise.insert hs fun x hx _ => ⟨by rw [Sym2.eq_swap]; exact h x hx, h x hx⟩

/-- A homogeneous set of type `β + 1` is the same as a head of type `β`. -/
theorem succ_iff {c : Sym2 V → C} {i : C} {β : Ordinal.{u}} :
    (∃ s, Homogeneous c i s ∧ typeLT s = β + 1) ↔ ∃ s y, Head c i s y β := by
  constructor
  · rintro ⟨s, hs, ht⟩
    obtain ⟨t, y, rfl, h1, h2⟩ := exists_top ht
    exact ⟨t, y, hs.subset (subset_insert _ _), h2, fun x hx =>
      ⟨h1 x hx, hs (mem_insert_of_mem _ hx) (mem_insert _ _) (h1 x hx).ne⟩⟩
  · rintro ⟨s, y, hs, rfl, h⟩
    exact ⟨insert y s, homogeneous_insert hs fun x hx => (h x hx).2,
      type_insert_top fun x hx => (h x hx).1⟩

/-- **Endpoint equivalence.** A homogeneous set of type `β + 2` is an edge `y < z` of colour `i`
with an `i`-homogeneous set of type `β` in the common `i`-neighbourhood below `y`. -/
theorem endpoint_iff {c : Sym2 V → C} {i : C} {β : Ordinal.{u}} :
    (∃ s, Homogeneous c i s ∧ typeLT s = β + 2) ↔
      ∃ s y z, Head c i s y β ∧ y < z ∧ c s(y, z) = i ∧ ∀ x ∈ s, c s(x, z) = i := by
  rw [show β + 2 = β + 1 + 1 by rw [add_assoc, one_add_one_eq_two], succ_iff]
  constructor
  · rintro ⟨s, z, hs, ht, h⟩
    obtain ⟨t, y, rfl, h1, h2⟩ := exists_top ht
    exact ⟨t, y, z, ⟨hs.subset (subset_insert _ _), h2, fun x hx =>
      ⟨h1 x hx, hs (mem_insert_of_mem _ hx) (mem_insert _ _) (h1 x hx).ne⟩⟩,
      (h y (mem_insert _ _)).1, (h y (mem_insert _ _)).2,
      fun x hx => (h x (mem_insert_of_mem _ hx)).2⟩
  · rintro ⟨s, y, z, ⟨hs, ht, h⟩, hyz, hc, hz⟩
    refine ⟨insert y s, z, homogeneous_insert hs fun x hx => (h x hx).2, ?_, ?_⟩
    · rw [type_insert_top fun x hx => (h x hx).1, ht]
    · rintro x (rfl | hx)
      · exact ⟨hyz, hc⟩
      · exact ⟨(h x hx).1.trans hyz, hz x hx⟩

/-- Initial segments of a well-order of type `κ.ord` are smaller than `κ`. -/
theorem mk_Iic_lt {W : Type u} [LinearOrder W] [WellFoundedLT W] {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hW : typeLT W = κ.ord) (a : W) : #(Iic a) < κ := by
  have h1 : #(Iio a) < κ := by
    have h := typein_lt_type (α := W) (· < ·) a
    rw [hW, lt_ord] at h
    exact h
  have h2 : Iic a = insert a (Iio a) := by ext x; simp [le_iff_eq_or_lt]
  rw [h2]
  exact mk_insert_le.trans_lt (add_lt_of_lt hκ h1 (one_lt_aleph0.trans_le hκ))

/-- **Bounded trace.** With no homogeneous set of type `κ + 2`, each further `i`-successor `z` of
the endpoint is joined in colour `i` to a bounded part of the head only. -/
theorem trace_bounded {c : Sym2 V → C} {i : C} {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hno : ¬ ∃ s, Homogeneous c i s ∧ typeLT s = κ.ord + 2) {s : Set V} {y z : V}
    (hs : Head c i s y κ.ord) (hyz : y < z) (hc : c s(y, z) = i) :
    ∃ b ∈ s, ∀ x ∈ s, b ≤ x → c s(x, z) ≠ i := by
  by_contra! hcon
  apply hno
  let T : Set s := {x | c s(x.1, z) = i}
  have hT : κ ≤ #T := by
    by_contra! hlt
    have h1 : #(⋃ x ∈ T, Iic x) < κ :=
      (card_biUnion_lt_iff_forall_of_isRegular hκ hlt).2 fun x _ =>
        mk_Iic_lt hκ.aleph0_le hs.2.1 x
    have h2 : (⋃ x ∈ T, Iic x) = (univ : Set s) := by
      refine eq_univ_of_forall fun b => ?_
      obtain ⟨x, hx, hbx, hxz⟩ := hcon b.1 b.2
      exact mem_iUnion₂.2 ⟨⟨x, hx⟩, hxz, hbx⟩
    rw [h2, mk_univ, ← card_type (α := s) (· < ·), hs.2.1, card_ord] at h1
    exact lt_irrefl _ h1
  let U : Set V := Subtype.val '' T
  have hU : κ.ord ≤ typeLT U := by
    rw [ord_le, card_type, mk_image_eq Subtype.val_injective]
    exact hT
  obtain ⟨t, htU, ht⟩ := exists_subset_type_eq hU
  have hts : t ⊆ s := fun x hx => by
    obtain ⟨w, -, rfl⟩ := htU hx
    exact w.2
  refine endpoint_iff.2 ⟨t, y, z, ⟨hs.1.subset hts, ht, fun x hx => hs.2.2 x (hts hx)⟩,
    hyz, hc, fun x hx => ?_⟩
  obtain ⟨w, hw, rfl⟩ := htU hx
  exact hw

/-- A large set contains a large set avoiding fewer-than-`lam`-sized forbidden sets. -/
theorem exists_free {lam : Cardinal.{u}} (hlam : lam.IsRegular) (hV : typeLT V = lam.ord)
    (D : V → Set V) (hD : ∀ y, #(D y) < lam) {A : Set V} (hA : lam ≤ #A) :
    ∃ B ⊆ A, lam ≤ #B ∧ ∀ y ∈ B, ∀ z ∈ B, y < z → z ∉ D y := by
  obtain ⟨B, hB⟩ := zorn_subset {B : Set V | B ⊆ A ∧ ∀ y ∈ B, ∀ z ∈ B, y < z → z ∉ D y} (by
    intro K hK hchain
    refine ⟨⋃₀ K, ⟨sUnion_subset fun B hB => (hK hB).1, ?_⟩, fun B hB => subset_sUnion_of_mem hB⟩
    rintro y ⟨B, hB, hy⟩ z ⟨B', hB', hz⟩ hyz
    rcases hchain.total hB hB' with h | h
    · exact (hK hB').2 y (h hy) z hz hyz
    · exact (hK hB).2 y hy z (h hz) hyz)
  refine ⟨B, hB.prop.1, ?_, hB.prop.2⟩
  by_contra! hlt
  have h1 : #(⋃ y ∈ B, (D y ∪ Iic y)) < lam :=
    (card_biUnion_lt_iff_forall_of_isRegular hlam hlt).2 fun y _ =>
      (mk_union_le _ _).trans_lt
        (add_lt_of_lt hlam.aleph0_le (hD y) (mk_Iic_lt hlam.aleph0_le hV y))
  obtain ⟨a, haA, ha⟩ : ∃ a ∈ A, a ∉ ⋃ y ∈ B, (D y ∪ Iic y) := by
    by_contra! h
    exact absurd (hA.trans (mk_le_mk_of_subset h)) (not_le.2 h1)
  have ha' : ∀ y ∈ B, a ∉ D y ∧ y < a := fun y hy => by
    have : a ∉ D y ∪ Iic y := fun h => ha (mem_iUnion₂.2 ⟨y, hy, h⟩)
    exact ⟨fun h => this (Or.inl h), not_le.1 fun h => this (Or.inr h)⟩
  have hins : insert a B ∈ {B : Set V | B ⊆ A ∧ ∀ y ∈ B, ∀ z ∈ B, y < z → z ∉ D y} := by
    refine ⟨insert_subset haA hB.prop.1, ?_⟩
    rintro y (rfl | hy) z (rfl | hz) hyz
    · exact absurd hyz (lt_irrefl _)
    · exact absurd (ha' z hz).2 hyz.asymm
    · exact (ha' y hy).1
    · exact hB.prop.2 y hy z hz hyz
  exact (ha' a (hB.le_of_ge hins (subset_insert _ _) (mem_insert _ _))).2.false

/-- **Large degree.** Inside any set `A` of full size there is a head of type `κ⁺` whose endpoint
has `lam` many further successors in `A` of the head's own colour. -/
theorem exists_large_head {κ lam : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hlam : lam.IsRegular)
    (hV : typeLT V = lam.ord) (hC : #C ≤ κ) (h2 : 2 ^ κ < lam) (c : Sym2 V → C)
    {A : Set V} (hA : lam ≤ #A) :
    ∃ i s y, s ⊆ A ∧ y ∈ A ∧ Head c i s y (Order.succ κ).ord ∧
      lam ≤ #{z | z ∈ A ∧ y < z ∧ c s(y, z) = i} := by
  let N : V → C → Set V := fun y i => {z | z ∈ A ∧ y < z ∧ c s(y, z) = i}
  let L : V → Set C := fun y => {i | lam ≤ #(N y i)}
  have hκl : κ < lam := (cantor κ).trans h2
  -- few successors have a colour that is not large at `y`
  let D : V → Set V := fun y => ⋃ i ∈ (L y)ᶜ, N y i
  have hD : ∀ y, #(D y) < lam := fun y =>
    (card_biUnion_lt_iff_forall_of_isRegular hlam
      ((mk_set_le _).trans_lt (hC.trans_lt hκl))).2 fun i hi => not_le.1 hi
  -- make the set of large colours constant
  obtain ⟨P, hP⟩ := infinite_pigeonhole_card (fun y : A => L y.1) lam hA hlam.aleph0_le (by
    rw [hlam.cof_ord, mk_set]
    exact (power_le_power_left two_ne_zero hC).trans_lt h2)
  let A1 : Set V := Subtype.val '' ((fun y : A => L y.1) ⁻¹' {P})
  have hA1 : lam ≤ #A1 := by rw [mk_image_eq Subtype.val_injective]; exact hP
  have hA1A : A1 ⊆ A := by rintro _ ⟨y, -, rfl⟩; exact y.2
  have hL : ∀ y ∈ A1, L y = P := by rintro _ ⟨y, hy, rfl⟩; exact hy
  obtain ⟨B, hBA, hB, hfree⟩ := exists_free hlam hV D hD hA1
  obtain ⟨i, s, hs, ht⟩ := erdos_rado_wellOrder (V := B) hκ hC (h2.trans_le hB)
    fun p => c (p.map Subtype.val)
  obtain ⟨t, y, h1, h3, h4⟩ := succ_iff.1 ⟨s, hs, ht⟩
  have hmono : StrictMono fun x : t => (x.1.1 : V) := fun _ _ h => h
  refine ⟨i, range fun x : t => (x.1.1 : V), y.1, ?_, hA1A (hBA y.2), ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩; exact hA1A (hBA x.1.2)
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    exact h1 a.2 b.2 fun h => hab (congrArg Subtype.val h)
  · rw [← h3]; exact (hmono.orderIso _).ordinalType_congr.symm
  · rintro _ ⟨x, rfl⟩; exact h4 x.1 x.2
  · obtain ⟨x, hx⟩ : t.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      have h5 : (Order.succ κ).ord = 0 := by rw [← h3]; simp
      rw [ord_eq_zero] at h5
      exact (Order.succ_ne_bot κ) h5
    obtain ⟨hxy, hc⟩ := h4 x hx
    have hi : i ∈ L x.1 := by
      by_contra hi
      exact hfree x.1 x.2 y.1 y.2 hxy
        (mem_iUnion₂.2 ⟨i, hi, hA1A (hBA y.2), hxy, hc⟩)
    rw [hL _ (hBA x.2), ← hL _ (hBA y.2)] at hi
    exact hi

/-- **Uniform rectangle.** If there is no homogeneous set of type `κ⁺ + 2`, then inside any full
size set `A` there are a colour `i`, a head `s` with endpoint `y`, a cut `b ∈ s` and a set `Z ⊆ A`
of size `lam` above `y`, with `y` joined to `Z` in colour `i` and no edge of colour `i` between
the part of `s` from `b` on and `Z`. -/
theorem rectangle {κ lam : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hlam : lam.IsRegular)
    (hV : typeLT V = lam.ord) (hC : #C ≤ κ) (h2 : 2 ^ κ < lam) (c : Sym2 V → C)
    (hno : ∀ i, ¬ ∃ s, Homogeneous c i s ∧ typeLT s = (Order.succ κ).ord + 2)
    {A : Set V} (hA : lam ≤ #A) :
    ∃ i s y b, ∃ Z ⊆ A, s ⊆ A ∧ y ∈ A ∧ Head c i s y (Order.succ κ).ord ∧ b ∈ s ∧ lam ≤ #Z ∧
      (∀ z ∈ Z, y < z ∧ c s(y, z) = i) ∧ ∀ x ∈ s, b ≤ x → ∀ z ∈ Z, c s(x, z) ≠ i := by
  obtain ⟨i, s, y, hsA, hyA, hs, hdeg⟩ := exists_large_head hκ hlam hV hC h2 c hA
  let N : Set V := {z | z ∈ A ∧ y < z ∧ c s(y, z) = i}
  have hb : ∀ z : N, ∃ b : s, ∀ x ∈ s, b.1 ≤ x → c s(x, z.1) ≠ i := fun z => by
    obtain ⟨b, hb, h⟩ := trace_bounded (isRegular_succ hκ) (hno i) hs z.2.2.1 z.2.2.2
    exact ⟨⟨b, hb⟩, h⟩
  choose f hf using hb
  have hs' : #s < lam := by
    rw [← card_type (α := s) (· < ·), hs.2.1, card_ord]
    exact (Order.succ_le_of_lt (cantor κ)).trans_lt h2
  obtain ⟨b, hZ⟩ := infinite_pigeonhole_card f lam hdeg hlam.aleph0_le (by rwa [hlam.cof_ord])
  refine ⟨i, s, y, b.1, Subtype.val '' (f ⁻¹' {b}), ?_, hsA, hyA, hs, b.2, ?_, ?_, ?_⟩
  · rintro _ ⟨z, -, rfl⟩; exact z.2.1
  · rw [mk_image_eq Subtype.val_injective]; exact hZ
  · rintro _ ⟨z, -, rfl⟩; exact z.2.2
  · rintro x hx hbx _ ⟨z, hz, rfl⟩
    have : f z = b := hz
    exact hf z x hx (by rw [this]; exact hbx)

/-- Under GCH, a counterexample to `ω₃ → (ω₂ + 2)²_C` with `#C ≤ ℵ₁` has a uniform rectangle
inside every set of size `ℵ₃`. -/
theorem omega_three_rectangle (h : GCH) (hC : #C ≤ ℵ_ 1) (c : Sym2 (ω_ (3 : Ordinal.{u})).ToType → C)
    (hno : ∀ i, ¬ ∃ s, Homogeneous c i s ∧ typeLT s = ω_ (2 : Ordinal.{u}) + 2)
    {A : Set (ω_ (3 : Ordinal.{u})).ToType} (hA : ℵ_ 3 ≤ #A) :
    ∃ i s y b, ∃ Z ⊆ A, s ⊆ A ∧ y ∈ A ∧ Head c i s y (ω_ 2) ∧ b ∈ s ∧ ℵ_ 3 ≤ #Z ∧
      (∀ z ∈ Z, y < z ∧ c s(y, z) = i) ∧ ∀ x ∈ s, b ≤ x → ∀ z ∈ Z, c s(x, z) ≠ i := by
  have e2 : Order.succ (ℵ_ (1 : Ordinal.{u})) = ℵ_ 2 := by
    rw [succ_aleph, one_add_one_eq_two]
  have e3 : Order.succ (ℵ_ (2 : Ordinal.{u})) = ℵ_ 3 := by
    rw [succ_aleph, two_add_one_eq_three]
  have p : (2 : Cardinal.{u}) ^ ℵ_ (1 : Ordinal.{u}) = ℵ_ 2 := by
    have := two_power_aleph_nat.{u} h 1
    norm_num at this
    exact this
  have hω : (Order.succ (ℵ_ (1 : Ordinal.{u}))).ord = ω_ 2 := by rw [e2, ord_aleph]
  have := rectangle (κ := ℵ_ 1) (lam := ℵ_ 3) (aleph0_le_aleph _)
    (by rw [← e3]; exact isRegular_succ (aleph0_le_aleph _)) (by rw [type_toType, ord_aleph])
    hC (by rw [p, ← e3]; exact Order.lt_succ _) c (by rw [hω]; exact hno) hA
  rwa [hω] at this

omit [LinearOrder V] [WellFoundedLT V] in
/-- Simultaneous thinning: cut vectors for `M` many heads can be made constant when `κ ^ #M < lam`.
That the candidate set `Z` is large for all heads at once is a hypothesis. -/
theorem uniform_cut_vector {M : Type u} {κ lam : Cardinal.{u}} (hlam : lam.IsRegular)
    (s : M → Set V) (hs : ∀ m, #(s m) ≤ κ) (hM : κ ^ #M < lam) {Z : Set V} (hZ : lam ≤ #Z)
    (R : M → V → V → Prop) (hR : ∀ z ∈ Z, ∀ m, ∃ b ∈ s m, R m b z) :
    ∃ b : ∀ m, s m, ∃ Z' ⊆ Z, lam ≤ #Z' ∧ ∀ z ∈ Z', ∀ m, R m (b m) z := by
  have h : ∀ z : Z, ∀ m, ∃ b : s m, R m b.1 z.1 := fun z m => by
    obtain ⟨b, hb, h⟩ := hR z.1 z.2 m
    exact ⟨⟨b, hb⟩, h⟩
  choose f hf using h
  obtain ⟨b, hb⟩ := infinite_pigeonhole_card f lam hZ hlam.aleph0_le (by
    rw [hlam.cof_ord, mk_pi]
    exact ((prod_le_prod _ _ hs).trans (by simp)).trans_lt hM)
  refine ⟨b, Subtype.val '' (f ⁻¹' {b}), ?_, ?_, ?_⟩
  · rintro _ ⟨z, -, rfl⟩; exact z.2
  · rw [mk_image_eq Subtype.val_injective]; exact hb
  · rintro _ ⟨z, hz, rfl⟩ m
    have : f z = b := hz
    rw [← this]; exact hf z m

end EndpointObstruction

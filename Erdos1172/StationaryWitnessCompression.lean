/-
Stationary compression of bounded witnesses.

`X` is a well-order whose type is an uncountable regular cardinal `λ`. For a pair colouring of `X`
in few colours, there are a stationary set of points of a fixed cofinality `θ`, one cut `b` and one
palette `P`, such that for every point `y` of the stationary set the colours having a homogeneous
head of type `μ` joined to `y` are exactly those of `P`, and such heads already exist below `b`.

The heads still depend on `y`. This is a reduction and proves no partition relation.
Clubs, stationary sets and Fodor's lemma are Mathlib's.
-/
import Erdos1172.OrdinalPartition
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Regular

open Cardinal Ordinal Set

universe u

namespace OrdinalPartition

/-! ### Bounds below a point -/

section Bounds

variable {X : Type u} [LinearOrder X]

/-- Fewer than `cf y` cuts below `y` have a common strict bound below `y`. -/
theorem exists_common_cut {ι : Type u} {y : X} (hι : #ι < Order.cof (Iio y)) (g : ι → X)
    (hg : ∀ j, g j < y) : ∃ b < y, ∀ j, g j < b := by
  have h : ¬ IsCofinal (range fun j => (⟨g j, hg j⟩ : Iio y)) := fun h =>
    ((Order.cof_le h).trans mk_range_le).not_gt hι
  obtain ⟨b, hb⟩ := not_isCofinal_iff.mp h
  exact ⟨b, b.2, fun j => hb _ ⟨j, rfl⟩⟩

/-- Below a point of infinite cofinality there is no largest element. -/
theorem exists_between_of_cof {y : X} (hy : ℵ₀ ≤ Order.cof (Iio y)) {x : X} (hx : x < y) :
    ∃ z, x < z ∧ z < y := by
  obtain ⟨b, hb, h⟩ := exists_common_cut (ι := PUnit.{u+1}) (y := y)
    (by simpa using one_lt_aleph0.trans_le hy) (fun _ => x) (fun _ => hx)
  exact ⟨b, h ⟨⟩, hb⟩

/-- A set of size at least `μ` below a point of infinite cofinality less than `μ` has an initial
part of size at least `μ` that is bounded below the point. -/
theorem exists_bounded_part {μ : Cardinal.{u}} (hμ : μ.IsRegular) {y : X}
    (h0 : ℵ₀ ≤ Order.cof (Iio y)) (hy : Order.cof (Iio y) < μ) {H : Set X} (hH : H ⊆ Iio y)
    (hHμ : μ ≤ #H) : ∃ b < y, μ ≤ #↑(H ∩ Iio b) := by
  obtain ⟨D, hD, hDc⟩ := Order.exists_cof_eq (Iio y)
  by_contra! hcon
  have hsub : H ⊆ ⋃ d : D, H ∩ Iic d.1.1 := by
    intro x hx
    obtain ⟨d, hd, hxd⟩ := hD ⟨x, hH hx⟩
    exact mem_iUnion.mpr ⟨⟨d, hd⟩, hx, hxd⟩
  refine ((mk_le_mk_of_subset hsub).trans_lt ?_).not_ge hHμ
  refine (card_iUnion_lt_iff_forall_of_isRegular hμ (hDc.trans_lt hy)).mpr fun d => ?_
  obtain ⟨z, hz, hzy⟩ := exists_between_of_cof h0 d.1.2
  exact (mk_le_mk_of_subset (inter_subset_inter_right H fun x hx => lt_of_le_of_lt hx hz)).trans_lt
    (hcon z hzy)

/-- **Bounded subhead**, with exact order type. -/
theorem exists_bounded_subhead [WellFoundedLT X] {μ : Cardinal.{u}} (hμ : μ.IsRegular) {y : X}
    (h0 : ℵ₀ ≤ Order.cof (Iio y)) (hy : Order.cof (Iio y) < μ) {H : Set X} (hH : H ⊆ Iio y)
    (hHμ : μ ≤ #H) : ∃ b < y, ∃ K ⊆ H, K ⊆ Iio b ∧ typeLT K = μ.ord := by
  obtain ⟨b, hb, h⟩ := exists_bounded_part hμ h0 hy hH hHμ
  obtain ⟨K, hK, hKt⟩ := exists_subset_type_eq (s := H ∩ Iio b) (β := μ.ord)
    (by rwa [ord_le, card_type])
  exact ⟨b, hb, K, fun x hx => (hK hx).1, fun x hx => (hK hx).2, hKt⟩

end Bounds

/-! ### Stationary sets -/

section Stationary

variable {X : Type u} [LinearOrder X] [WellFoundedLT X] [IsRegularCardinalOrder X]

/-- The points of cofinality `θ` form a stationary set, for regular `θ < λ`. -/
theorem isStationary_cof {θ : Cardinal.{u}} (hθ : θ.IsRegular) (hθX : θ < #X) :
    IsStationary {y : X | Order.cof (Iio y) = θ} := by
  intro t ht
  let F : X → X := Subtype.val ∘ Order.enum t ht.isCofinal
  have hF : Order.IsNormal F := ht.isNormal_enum
  obtain ⟨a, ha⟩ := typein_surj (α := X) (· < ·) (o := θ.ord)
    (by rw [← ord_cardinalMk]; exact ord_lt_ord.mpr hθX)
  have hac : Order.cof (Iio a) = θ := by rw [Order.cof_Iio, ha, hθ.cof_ord]
  have h0 : ℵ₀ ≤ Order.cof (Iio a) := hac ▸ hθ.aleph0_le
  have hlim : Order.IsSuccLimit a := by
    refine ⟨fun hmin => ?_, fun b hb => ?_⟩
    · have : IsEmpty (Iio a) := ⟨fun x => (hmin.not_lt x.2)⟩
      rw [Order.cof_eq_zero] at h0
      exact aleph0_pos.not_ge h0
    · obtain ⟨z, hz, hz'⟩ := exists_between_of_cof h0 hb.lt
      exact hb.2 hz hz'
  refine ⟨F a, ?_, (Order.enum t ht.isCofinal a).2⟩
  refine Eq.trans (Eq.symm ?_) hac
  refine Order.cof_congr_of_strictMono
    (f := fun x : Iio a => (⟨F x, hF.strictMono x.2⟩ : Iio (F a)))
    (fun x z h => hF.strictMono h) ?_
  rintro ⟨z, hz⟩
  obtain ⟨b, hb, hzb⟩ := (hF.lt_iff_exists_lt hlim).mp hz
  exact ⟨_, ⟨⟨b, hb⟩, rfl⟩, hzb.le⟩

/-- A map with fewer than `λ` values is constant on a stationary part of any stationary set. -/
theorem exists_stationary_fibre (hX : ℵ₀ < #X) {S : Set X} (hS : IsStationary S) {B : Type u}
    (hB : #B < #X) (g : X → B) : ∃ b, IsStationary (S ∩ g ⁻¹' {b}) := by
  have hc : Order.cof X = #X := Order.cof_eq_cardinalMk
  refine (isStationary_iUnion_iff (hc ▸ hX.ne') (by simpa [hc] using hB)).mp (hS.mono ?_)
  exact fun x hx => mem_iUnion.mpr ⟨g x, hx, rfl⟩

/-- A stationary set has full size. -/
theorem mk_of_isStationary {S : Set X} (hS : IsStationary S) : #X ≤ #S := by
  rw [← Order.cof_eq_cardinalMk (α := X)]
  exact Order.cof_le hS.isCofinal

/-- **Uniform cut and palette**, abstract form. `W y i b` says that the cut `b` works for colour `i`
at `y`; it is monotone in `b`. If each point of `S` has cofinality greater than the number of
colours, then on a stationary part of `S` one cut works for all available colours, and the set of
available colours is constant. -/
theorem exists_stationary_uniform_cut {C : Type u} (hX : ℵ₀ < #X) (hC : 2 ^ #C < #X)
    {S : Set X} (hS : IsStationary S) (hcof : ∀ y ∈ S, #C < Order.cof (Iio y))
    (W : X → C → X → Prop) (hW : ∀ y i b b', b ≤ b' → W y i b → W y i b') :
    ∃ S' ⊆ S, ∃ (b : X) (P : Set C), IsStationary S' ∧ ∀ y ∈ S', b < y ∧
      (∀ i, i ∈ P ↔ ∃ b' < y, W y i b') ∧ ∀ i ∈ P, W y i b := by
  classical
  have key : ∀ y : X, ∃ b, y ∈ S → b < y ∧ ∀ i, (∃ b' < y, W y i b') → W y i b := by
    intro y
    by_cases hy : y ∈ S
    swap; · exact ⟨y, fun h => absurd h hy⟩
    choose g hg hgW using fun i : {i // ∃ b' < y, W y i b'} => i.2
    obtain ⟨b, hb, h⟩ := exists_common_cut ((mk_subtype_le _).trans_lt (hcof y hy)) g hg
    exact ⟨b, fun _ => ⟨hb, fun i hi => hW _ _ _ _ (h ⟨i, hi⟩).le (hgW ⟨i, hi⟩)⟩⟩
  choose f hf using key
  obtain ⟨b, hb⟩ := exists_isStationary_preimage_singleton
    (by rw [Order.cof_eq_cardinalMk]; exact hX.ne') hS (fun y hy => (hf y hy).1)
  obtain ⟨P, hP⟩ := exists_stationary_fibre hX hb (B := Set C) (by rwa [mk_set])
    (fun y => {i | ∃ b' < y, W y i b'})
  refine ⟨(S ∩ f ⁻¹' {b}) ∩ (fun y => {i | ∃ b' < y, W y i b'}) ⁻¹' {P},
    fun y hy => hy.1.1, b, P, hP, ?_⟩
  rintro y ⟨⟨hy, hyb⟩, hyP⟩
  have hyb : f y = b := hyb
  have hyP : {i | ∃ b' < y, W y i b'} = P := hyP
  obtain ⟨h1, h2⟩ := hf y hy
  rw [hyb] at h1 h2
  exact ⟨h1, fun i => by rw [← hyP]; rfl, fun i hi => h2 i (by rw [← hyP] at hi; exact hi)⟩

end Stationary

/-! ### Homogeneous heads -/

section Heads

variable {X C : Type u} [LinearOrder X] [WellFoundedLT X]

/-- Below `b` there is an `i`-homogeneous set of type `μ`, joined to `y` in colour `i`. -/
def HeadBelow (c : Sym2 X → C) (μ : Cardinal.{u}) (y : X) (i : C) (b : X) : Prop :=
  ∃ H ⊆ Iio b, Homogeneous c i H ∧ (∀ x ∈ H, c s(x, y) = i) ∧ typeLT H = μ.ord

theorem HeadBelow.mono {c : Sym2 X → C} {μ : Cardinal.{u}} {y : X} {i : C} {b b' : X}
    (h : HeadBelow c μ y i b) (hb : b ≤ b') : HeadBelow c μ y i b' := by
  obtain ⟨H, h1, h2⟩ := h
  exact ⟨H, h1.trans (Iio_subset_Iio hb), h2⟩

/-- A head below `y` can be replaced by one bounded below `y`. -/
theorem HeadBelow.exists_cut {c : Sym2 X → C} {μ : Cardinal.{u}} (hμ : μ.IsRegular) {y : X}
    {i : C} (h0 : ℵ₀ ≤ Order.cof (Iio y)) (hy : Order.cof (Iio y) < μ)
    (h : HeadBelow c μ y i y) : ∃ b < y, HeadBelow c μ y i b := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  obtain ⟨b, hb, K, hK, hKb, hKt⟩ := exists_bounded_subhead hμ h0 hy h1
    (by rw [← card_type (· < · : H → H → Prop), h4, card_ord])
  exact ⟨b, hb, K, hKb, h2.subset hK, fun x hx => h3 x (hK hx), hKt⟩

/-- One cut `b` and one palette `P` serve all points of the stationary set `S`. -/
structure Compressed (c : Sym2 X → C) (μ θ : Cardinal.{u}) (S : Set X) (b : X) (P : Set C) :
    Prop where
  stationary : IsStationary S
  cof_eq : ∀ y ∈ S, Order.cof (Iio y) = θ
  cut_lt : ∀ y ∈ S, b < y
  /-- the palette consists of all colours with a head anywhere below `y` -/
  mem_palette : ∀ y ∈ S, ∀ i, i ∈ P ↔ HeadBelow c μ y i y
  /-- for those colours there is a head below the common cut -/
  head : ∀ y ∈ S, ∀ i ∈ P, HeadBelow c μ y i b

variable [IsRegularCardinalOrder X]

/-- **Stationary witness compression.** `λ = #X` is regular uncountable, `#C < θ < μ` with
`μ` regular, `θ` infinite and `2 ^ #C < λ`. It applies inside any stationary set `S₀` of points of
cofinality `θ`. -/
theorem exists_compressed_of_stationary {θ μ : Cardinal.{u}} (hX : ℵ₀ < #X) (hθ : ℵ₀ ≤ θ)
    (hμ : μ.IsRegular) (hCθ : #C < θ) (hθμ : θ < μ) (hC : 2 ^ #C < #X) {S₀ : Set X}
    (hS : IsStationary S₀) (hS₀ : ∀ y ∈ S₀, Order.cof (Iio y) = θ) (c : Sym2 X → C) :
    ∃ S ⊆ S₀, ∃ b P, Compressed c μ θ S b P := by
  obtain ⟨S, hSS, b, P, hst, h⟩ := exists_stationary_uniform_cut hX hC hS
    (fun y hy => by rwa [hS₀ y hy]) (HeadBelow c μ) (fun _ _ _ _ hb h => h.mono hb)
  refine ⟨S, hSS, b, P, hst, fun y hy => hS₀ y (hSS hy), fun y hy => (h y hy).1,
    fun y hy i => ((h y hy).2.1 i).trans ⟨?_, fun hi => ?_⟩, fun y hy => (h y hy).2.2⟩
  · rintro ⟨b', hb', hh⟩; exact hh.mono hb'.le
  · have hc := hS₀ y (hSS hy)
    exact hi.exists_cut hμ (by rwa [hc]) (by rwa [hc])

theorem exists_compressed {θ μ : Cardinal.{u}} (hθ : θ.IsRegular) (hμ : μ.IsRegular)
    (hCθ : #C < θ) (hθμ : θ < μ) (hθX : θ < #X) (hC : 2 ^ #C < #X) (c : Sym2 X → C) :
    ∃ S b P, Compressed c μ θ S b P := by
  obtain ⟨S, -, h⟩ := exists_compressed_of_stationary (hθ.aleph0_le.trans_lt hθX) hθ.aleph0_le hμ
    hCθ hθμ hC (isStationary_cof hθ hθX) (fun _ h => h) c
  exact ⟨S, h⟩

omit [IsRegularCardinalOrder X] in
/-- Erdős–Rado inside a large set `Z`: some `y ∈ Z` has a head of type `κ⁺` consisting of points
of `Z`. -/
theorem exists_head_in {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hC : #C ≤ κ) {Z : Set X}
    (hZ : 2 ^ κ < #Z) (c : Sym2 X → C) :
    ∃ i, ∃ y ∈ Z, ∃ H ⊆ Z ∩ Iio y, Homogeneous c i H ∧ (∀ x ∈ H, c s(x, y) = i) ∧
      typeLT H = (Order.succ κ).ord := by
  obtain ⟨i, s, hs, ht⟩ := erdos_rado_wellOrder hκ hC hZ fun p => c (p.map Subtype.val)
  obtain ⟨y, hy⟩ := typein_surj (α := s) (· < ·) (o := (Order.succ κ).ord)
    (by rw [ht]; exact lt_add_one _)
  have hm : StrictMono fun x : Iio y => (x.1.1.1 : X) := fun _ _ h => h
  refine ⟨i, y.1.1, y.1.2, range fun x : Iio y => (x.1.1.1 : X), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩; exact ⟨x.1.1.2, x.2⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨z, rfl⟩ hne
    exact hs x.1.2 z.1.2 fun h => hne (congrArg Subtype.val h)
  · rintro _ ⟨x, rfl⟩
    exact hs x.1.2 y.2 fun h => (show x.1 < y from x.2).ne (Subtype.ext h)
  · rw [← (hm.orderIso _).ordinalType_congr, type_Iio_lt, hy]

omit [IsRegularCardinalOrder X] in
/-- For `μ = κ⁺` and `2 ^ κ < λ`, every full-size part `Z` of the stationary set contains, for some
colour **of the palette**, a point with a head lying in `Z`. In particular the palette is nonempty,
and colours outside it have no homogeneous set of type `κ⁺ + 1` with its top in `S`. -/
theorem Compressed.exists_head_in {κ θ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hC : #C ≤ κ)
    (h2 : 2 ^ κ < #X) {c : Sym2 X → C} {S : Set X} {b : X} {P : Set C}
    (h : Compressed c (Order.succ κ) θ S b P) {Z : Set X} (hZS : Z ⊆ S) (hZ : #X ≤ #Z) :
    ∃ i ∈ P, ∃ y ∈ Z, ∃ H ⊆ Z ∩ Iio y, Homogeneous c i H ∧ (∀ x ∈ H, c s(x, y) = i) ∧
      typeLT H = (Order.succ κ).ord := by
  obtain ⟨i, y, hy, H, hH, h1⟩ := OrdinalPartition.exists_head_in hκ hC (h2.trans_le hZ) c
  exact ⟨i, (h.mem_palette y (hZS hy) i).mpr ⟨H, fun x hx => (hH hx).2, h1⟩, y, hy, H, hH, h1⟩

theorem Compressed.palette_nonempty {κ θ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hC : #C ≤ κ)
    (h2 : 2 ^ κ < #X) {c : Sym2 X → C} {S : Set X} {b : X} {P : Set C}
    (h : Compressed c (Order.succ κ) θ S b P) : P.Nonempty := by
  obtain ⟨i, hi, -⟩ := h.exists_head_in hκ hC h2 subset_rfl (mk_of_isStationary h.stationary)
  exact ⟨i, hi⟩

end Heads

/-! ### The case `λ = ℵ₃`, `μ = ℵ₂`, `θ = ℵ₁`, countably many colours -/

section OmegaThree

theorem isRegular_aleph_nat (n : ℕ) : (ℵ_ (n : Ordinal.{u})).IsRegular := by
  cases n with
  | zero => simpa using isRegular_aleph0
  | succ n => exact_mod_cast isRegular_aleph_add_one (n : Ordinal.{u})

instance : IsRegularCardinalOrder (ω_ (3 : Ordinal.{u})).ToType := by
  rw [← ord_aleph]
  exact (by exact_mod_cast isRegular_aleph_nat 3 : (ℵ_ (3 : Ordinal.{u})).IsRegular)
    |>.isRegularCardinalOrder_toType

/-- Compression on `ω₃` for countably many colours; the only arithmetic used is `2^ℵ₀ < ℵ₃`. -/
theorem omega_three_compressed (h : (2 : Cardinal.{u}) ^ ℵ₀ < ℵ_ 3) {C : Type u} [Countable C]
    (c : Sym2 (ω_ (3 : Ordinal.{u})).ToType → C) :
    ∃ S b P, Compressed c (ℵ_ 2) (ℵ_ 1) S b P := by
  have hX : #(ω_ (3 : Ordinal.{u})).ToType = ℵ_ 3 := by simp
  have r1 : (ℵ_ (1 : Ordinal.{u})).IsRegular := by exact_mod_cast isRegular_aleph_nat 1
  have r2 : (ℵ_ (2 : Ordinal.{u})).IsRegular := by exact_mod_cast isRegular_aleph_nat 2
  have h12 : (1 : Ordinal.{u}) < 2 := one_lt_two
  have h13 : (1 : Ordinal.{u}) < 3 := by exact_mod_cast (by norm_num : (1 : ℕ) < 3)
  have h01 : ℵ₀ < ℵ_ (1 : Ordinal.{u}) := by
    rw [← aleph_zero]; exact aleph_lt_aleph.mpr zero_lt_one
  refine exists_compressed r1 r2 (mk_le_aleph0.trans_lt h01) (aleph_lt_aleph.mpr h12)
    (by rw [hX]; exact aleph_lt_aleph.mpr h13) ?_ c
  rw [hX]
  exact (power_le_power_left two_ne_zero mk_le_aleph0).trans_lt h

/-- With `2^ℵ₁ = ℵ₂` the palette is moreover nonempty. -/
theorem omega_three_compressed_nonempty (h : (2 : Cardinal.{u}) ^ ℵ_ (1 : Ordinal.{u}) = ℵ_ 2)
    {C : Type u} [Countable C] (c : Sym2 (ω_ (3 : Ordinal.{u})).ToType → C) :
    ∃ S b P, Compressed c (ℵ_ 2) (ℵ_ 1) S b P ∧ P.Nonempty := by
  have h23 : ℵ_ (2 : Ordinal.{u}) < ℵ_ 3 :=
    aleph_lt_aleph.mpr (by exact_mod_cast (by norm_num : (2 : ℕ) < 3))
  have hs : ℵ_ (2 : Ordinal.{u}) = Order.succ (ℵ_ 1) := by
    rw [succ_aleph, one_add_one_eq_two]
  obtain ⟨S, b, P, hS⟩ := omega_three_compressed
    ((power_le_power_left two_ne_zero (aleph0_le_aleph 1)).trans_lt (h ▸ h23)) c
  refine ⟨S, b, P, hS, ?_⟩
  rw [hs] at hS
  exact hS.palette_nonempty (aleph0_le_aleph 1) (mk_le_aleph0.trans (aleph0_le_aleph 1))
    (by rw [h]; simpa using h23)

end OmegaThree

end OrdinalPartition

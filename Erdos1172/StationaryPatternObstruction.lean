import Erdos1172.EndpointObstruction
import Mathlib.SetTheory.Cardinal.Cofinality.Club

/-!
# Stationary patterns in a counterexample to `ω₃ → (ω₂ + 2)²_ω`

`V` is a well-order of regular cardinal type, `q` is infinite with `2 ^ q < #V`, and heads have
type `q⁺`. For the open question, `#V = ℵ₃` and `q = ℵ₁` (this uses `2 ^ ℵ₁ = ℵ₂`).

The results are necessary conditions on a colouring without a homogeneous set of type `q⁺ + 2`.
They do not contradict each other as far as we know, and the arrow relation is not decided here.
-/

open Cardinal Ordinal Set Order
universe u
namespace StationaryPattern
open OrdinalPartition EndpointObstruction

variable {V C : Type u} [LinearOrder V] [WellFoundedLT V]

/-- Colours having a head of type `q⁺` below `y`. -/
def pal (c : Sym2 V → C) (q : Cardinal.{u}) (y : V) : Set C :=
  {i | ∃ s, Head c i s y (succ q).ord}

/-- Balanced Erdős–Rado inside a set, with the top point recorded. -/
theorem exists_head {q : Cardinal.{u}} (hq : ℵ₀ ≤ q) (hC : #C ≤ q) (c : Sym2 V → C)
    {A : Set V} (hA : 2 ^ q < #A) :
    ∃ i s y, s ⊆ A ∧ y ∈ A ∧ Head c i s y (succ q).ord := by
  obtain ⟨i, s, hs, ht⟩ := erdos_rado_wellOrder (V := A) hq hC hA fun p => c (p.map Subtype.val)
  obtain ⟨t, y, h1, h3, h4⟩ := succ_iff.1 ⟨s, hs, ht⟩
  have hmono : StrictMono fun x : t => (x.1.1 : V) := fun _ _ h => h
  refine ⟨i, range fun x : t => (x.1.1 : V), y.1, ?_, y.2, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩; exact x.1.2
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    exact h1 a.2 b.2 fun h => hab (congrArg Subtype.val h)
  · rw [← h3]; exact (hmono.orderIso _).ordinalType_congr.symm
  · rintro _ ⟨x, rfl⟩; exact h4 x.1 x.2

theorem Head.mk_eq {c : Sym2 V → C} {i : C} {s : Set V} {y : V} {k : Cardinal.{u}}
    (h : Head c i s y k.ord) : #s = k := by
  rw [← card_type (α := s) (· < ·), h.2.1, card_ord]

theorem Head.nonempty {c : Sym2 V → C} {i : C} {s : Set V} {y : V} {q : Cardinal.{u}}
    (h : Head c i s y (succ q).ord) : s.Nonempty := by
  by_contra hs
  have h1 := Head.mk_eq h
  have h2 : #s = 0 := by rw [not_nonempty_iff_eq_empty.1 hs]; simp
  exact succ_ne_bot q (h1.symm.trans h2)

/-- **Forbidden edge.** Without a homogeneous set of type `q⁺ + 2`, a later point joined to the top
of a head in the head's colour has at most `q` neighbours of that colour on the head. -/
theorem trace_small {c : Sym2 V → C} {i : C} {q : Cardinal.{u}}
    (hno : ¬ ∃ s, Homogeneous c i s ∧ typeLT s = (succ q).ord + 2) {s : Set V} {y z : V}
    (hs : Head c i s y (succ q).ord) (hyz : y < z) (hc : c s(y, z) = i) :
    #{x | x ∈ s ∧ c s(x, z) = i} < succ q := by
  by_contra! hlt
  have hU : (succ q).ord ≤ typeLT {x | x ∈ s ∧ c s(x, z) = i} := by rwa [ord_le, card_type]
  obtain ⟨t, htU, ht⟩ := exists_subset_type_eq hU
  exact hno (endpoint_iff.2 ⟨t, y, z, ⟨hs.1.subset fun x hx => (htU hx).1, ht,
    fun x hx => hs.2.2 x (htU hx).1⟩, hyz, hc, fun x hx => (htU hx).2⟩)

/-- A head is bounded below its top unless the top has cofinality `q⁺`. -/
theorem head_bounded {c : Sym2 V → C} {i : C} {q : Cardinal.{u}} (hq : ℵ₀ ≤ q) {s : Set V} {y : V}
    (hs : Head c i s y (succ q).ord) (hy : Order.cof (Iio y) ≠ succ q) :
    ∃ b : Iio y, ∀ x ∈ s, x < b.1 := by
  by_contra! hcon
  apply hy
  let f : s → Iio y := fun x => ⟨x.1, (hs.2.2 x.1 x.2).1⟩
  have hf : StrictMono f := fun _ _ h => h
  have hcof : IsCofinal (range f) := fun b => by
    obtain ⟨x, hx, hbx⟩ := hcon b
    exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, hbx⟩
  rw [← Order.cof_congr_of_strictMono hf hcof, ← Ordinal.cof_type, hs.2.1]
  exact (isRegular_succ hq).cof_ord

section Regular
variable [IsRegularCardinalOrder V]

theorem isRegular_mk (h : ℵ₀ ≤ #V) : (#V).IsRegular :=
  ⟨h, by rw [Cardinal.ord_cardinalMk, Ordinal.cof_type, Order.cof_eq_cardinalMk]⟩

theorem cof_ne {q : Cardinal.{u}} (hq : ℵ₀ ≤ q) (hV : 2 ^ q < #V) : Order.cof V ≠ ℵ₀ := by
  rw [Order.cof_eq_cardinalMk]
  exact (hq.trans_lt ((cantor q).trans hV)).ne'

theorem IsStationary.le_mk {S : Set V} (hS : IsStationary S) : #V ≤ #S := by
  rw [← Order.cof_eq_cardinalMk]; exact Order.cof_le hS.isCofinal

/-- Points of a fixed regular cofinality form a stationary set. -/
theorem isStationary_cof {m : Cardinal.{u}} (hm : m.IsRegular) (hmV : m < #V) :
    IsStationary {y : V | Order.cof (Iio y) = m} := by
  intro D hD
  have hlt : m.ord < typeLT V := by rwa [← Cardinal.ord_cardinalMk, ord_lt_ord]
  let a : V := Ordinal.enum (α := V) (· < ·) ⟨m.ord, hlt⟩
  have ha : Order.cof (Iio a) = m := by
    rw [Order.cof_Iio, show typein (α := V) (· < ·) a = m.ord from typein_enum _ hlt, hm.cof_ord]
  have hlim : IsSuccLimit a := by
    refine ⟨fun hmin => ?_, fun b hb => ?_⟩
    · have : IsEmpty (Iio a) := ⟨fun x => hmin.not_lt x.2⟩
      rw [Order.cof_eq_zero] at ha
      exact (aleph0_pos.trans_le hm.aleph0_le).ne ha
    · have h1 : Order.cof (Iio a) = 1 := Order.cof_eq_one_iff.2 ⟨⟨b, hb.lt⟩, fun x =>
        not_lt.1 fun h => hb.2 (show b < x.1 from h) x.2⟩
      rw [h1] at ha
      exact (one_lt_aleph0.trans_le hm.aleph0_le).ne ha
  let g : V → V := Subtype.val ∘ Order.enum D hD.isCofinal
  have hg : IsNormal g := hD.isNormal_enum
  refine ⟨g a, ?_, (Order.enum D hD.isCofinal a).2⟩
  let f : Iio a → Iio (g a) := fun x => ⟨g x.1, hg.strictMono x.2⟩
  have hf : StrictMono f := fun _ _ h => hg.strictMono h
  have hcof : IsCofinal (range f) := fun z => by
    by_contra! hcon
    refine (show z.1 < g a from z.2).not_ge ((hg.le_iff_forall_le hlim).2 fun x hx => ?_)
    exact (hcon _ ⟨⟨x, hx⟩, rfl⟩).le
  exact (Order.cof_congr_of_strictMono hf hcof).symm.trans ha

/-! ### Common palette and cut -/

/-- Every `y ∈ S` lies above `δ`, has palette `P`, and has heads `H y i ⊆ δ` for `i ∈ P`. -/
structure Coherent (c : Sym2 V → C) (q : Cardinal.{u}) (S : Set V) (P : Set C) (δ : V)
    (H : V → C → Set V) : Prop where
  lt : ∀ y ∈ S, δ < y
  pal_eq : ∀ y ∈ S, pal c q y = P
  head : ∀ y ∈ S, ∀ i ∈ P, Head c i (H y i) y (succ q).ord
  below : ∀ y ∈ S, ∀ i ∈ P, ∀ x ∈ H y i, x < δ

omit [IsRegularCardinalOrder V] in
theorem Coherent.mono {c : Sym2 V → C} {q : Cardinal.{u}} {S T : Set V} {P : Set C} {δ : V}
    {H : V → C → Set V} (h : Coherent c q S P δ H) (hT : T ⊆ S) : Coherent c q T P δ H :=
  ⟨fun y hy => h.lt y (hT hy), fun y hy => h.pal_eq y (hT hy), fun y hy => h.head y (hT hy),
    fun y hy => h.below y (hT hy)⟩

/-- **Common palette and cut**, by two pressing-down steps. -/
theorem common_cut {q : Cardinal.{u}} (hq : ℵ₀ ≤ q) (hV : 2 ^ q < #V) (hC : #C ≤ q)
    (c : Sym2 V → C) {E : Set V} (hE : IsStationary E)
    (hcof : ∀ y ∈ E, #C < Order.cof (Iio y) ∧ Order.cof (Iio y) ≠ succ q) :
    ∃ S ⊆ E, IsStationary S ∧ ∃ P δ H, Coherent c q S P δ H := by
  have h0 : ∀ y i, i ∈ pal c q y → ∃ s, Head c i s y (succ q).ord := fun _ _ h => h
  choose! H hH using h0
  have h1 : ∀ y ∈ E, ∃ d < y, ∀ i ∈ pal c q y, ∀ x ∈ H y i, x < d := fun y hy => by
    choose b hb using fun i : pal c q y => head_bounded hq (hH y i.1 i.2) (hcof y hy).2
    have hr : ¬ IsCofinal (range b) := fun h =>
      (Order.cof_le h).not_gt ((mk_range_le.trans (mk_set_le _)).trans_lt (hcof y hy).1)
    obtain ⟨d, hd⟩ := not_isCofinal_iff.1 hr
    exact ⟨d.1, d.2, fun i hi x hx => (hb ⟨i, hi⟩ x hx).trans (hd _ ⟨⟨i, hi⟩, rfl⟩)⟩
  choose! f hf hfH using h1
  obtain ⟨δ, hδ⟩ := exists_isStationary_preimage_singleton (cof_ne hq hV) hE hf
  have hU : E ∩ f ⁻¹' {δ} = ⋃ P : Set C, {y | y ∈ E ∩ f ⁻¹' {δ} ∧ pal c q y = P} := by
    ext y; simp
  rw [hU, isStationary_iUnion_iff (cof_ne hq hV) (by
    rw [Cardinal.lift_id, Cardinal.lift_id, Order.cof_eq_cardinalMk, mk_set]
    exact (power_le_power_left two_ne_zero hC).trans_lt hV)] at hδ
  obtain ⟨P, hP⟩ := hδ
  refine ⟨_, (fun y hy => by exact hy.1.1), hP, P, δ, H, ⟨?_, fun y hy => hy.2, ?_, ?_⟩⟩
  · rintro y ⟨⟨hy, hyδ⟩, -⟩; rw [← show f y = δ from hyδ]; exact hf y hy
  · rintro y ⟨-, hyP⟩ i hi; exact hH y i (hyP ▸ hi)
  · rintro y ⟨⟨hy, hyδ⟩, hyP⟩ i hi x hx
    rw [← show f y = δ from hyδ]; exact hfH y hy i (hyP ▸ hi) x hx

/-! ### Patterns modulo at most `q` disagreements -/

/-- `y` and `z` have the same neighbourhoods on `δ` up to at most `q` points. -/
def Almost (c : Sym2 V → C) (q : Cardinal.{u}) (δ y z : V) : Prop :=
  #{x | x < δ ∧ c s(x, y) ≠ c s(x, z)} < succ q

omit [WellFoundedLT V] [IsRegularCardinalOrder V] in
theorem Almost.symm {c : Sym2 V → C} {q : Cardinal.{u}} {δ y z : V} (h : Almost c q δ y z) :
    Almost c q δ z y := by
  have : {x | x < δ ∧ c s(x, z) ≠ c s(x, y)} = {x | x < δ ∧ c s(x, y) ≠ c s(x, z)} := by
    ext x; simp [ne_comm]
  unfold Almost; rw [this]; exact h

omit [WellFoundedLT V] [IsRegularCardinalOrder V] in
theorem Almost.trans {c : Sym2 V → C} {q : Cardinal.{u}} (hq : ℵ₀ ≤ q) {δ x y z : V}
    (h1 : Almost c q δ x y) (h2 : Almost c q δ y z) : Almost c q δ x z := by
  refine (mk_le_mk_of_subset (t := {w | w < δ ∧ c s(w, x) ≠ c s(w, y)} ∪
    {w | w < δ ∧ c s(w, y) ≠ c s(w, z)}) ?_).trans_lt ((mk_union_le _ _).trans_lt
      (add_lt_of_lt (hq.trans (le_succ q)) h1 h2))
  rintro w ⟨hw, hne⟩
  by_cases h : c s(w, x) = c s(w, y)
  · exact Or.inr ⟨hw, h ▸ hne⟩
  · exact Or.inl ⟨hw, h⟩

omit [WellFoundedLT V] [IsRegularCardinalOrder V] in
/-- Agreement off a set of at most `q` coordinates implies `Almost`. -/
theorem Almost.of_deleted {c : Sym2 V → C} {q : Cardinal.{u}} {δ y z : V} {B : Set V}
    (hB : #B < succ q) (h : ∀ x < δ, x ∉ B → c s(x, y) = c s(x, z)) : Almost c q δ y z :=
  (mk_le_mk_of_subset (s := {x | x < δ ∧ c s(x, y) ≠ c s(x, z)})
    fun x hx => by_contra fun hxB => hx.2 (h x hx.1 hxB)).trans_lt hB

variable {c : Sym2 V → C} {q : Cardinal.{u}} {S : Set V} {P : Set C} {δ : V} {H : V → C → Set V}

omit [IsRegularCardinalOrder V] in
/-- An edge with colour in `P` separates its endpoints on `q⁺` coordinates below `δ`. -/
theorem Coherent.not_almost (h : Coherent c q S P δ H) (hq : ℵ₀ ≤ q)
    (hno : ∀ i, ¬ ∃ s, Homogeneous c i s ∧ typeLT s = (succ q).ord + 2) {y z : V} (hy : y ∈ S)
    (hyz : y < z) (hc : c s(y, z) ∈ P) : ¬ Almost c q δ y z := by
  intro ha
  have hh := h.head y hy _ hc
  have h1 := trace_small (hno _) hh hyz rfl
  refine (Head.mk_eq hh).not_lt ((mk_le_mk_of_subset (t := {x | x ∈ H y (c s(y, z)) ∧
    c s(x, z) = c s(y, z)} ∪ {x | x < δ ∧ c s(x, y) ≠ c s(x, z)}) ?_).trans_lt
      ((mk_union_le _ _).trans_lt (add_lt_of_lt (hq.trans (le_succ q)) h1 ha)))
  intro x hx
  by_cases hxz : c s(x, z) = c s(y, z)
  · exact Or.inl ⟨hx, hxz⟩
  · exact Or.inr ⟨h.below y hy _ hc x hx, by rw [(hh.2.2 x hx).2]; exact Ne.symm hxz⟩

omit [IsRegularCardinalOrder V] in
/-- Every subset of `S` with more than `2 ^ q` points spans an edge with colour in `P`. -/
theorem Coherent.exists_edge (h : Coherent c q S P δ H) (hq : ℵ₀ ≤ q) (hC : #C ≤ q) {X : Set V}
    (hX : X ⊆ S) (hXc : 2 ^ q < #X) : ∃ y ∈ X, ∃ z ∈ X, y < z ∧ c s(y, z) ∈ P := by
  obtain ⟨i, s, z, hs, hz, hh⟩ := exists_head hq hC c hXc
  obtain ⟨y, hy⟩ := Head.nonempty hh
  refine ⟨y, hs hy, z, hz, (hh.2.2 y hy).1, ?_⟩
  rw [(hh.2.2 y hy).2, ← h.pal_eq z (hX hz)]
  exact ⟨s, hh⟩

omit [IsRegularCardinalOrder V] in
/-- A set of pairwise almost equal patterns has at most `2 ^ q` members. -/
theorem Coherent.class_small (h : Coherent c q S P δ H) (hq : ℵ₀ ≤ q) (hC : #C ≤ q)
    (hno : ∀ i, ¬ ∃ s, Homogeneous c i s ∧ typeLT s = (succ q).ord + 2) {Q : Set V} (hQ : Q ⊆ S)
    (ha : ∀ y ∈ Q, ∀ z ∈ Q, y < z → Almost c q δ y z) : #Q ≤ 2 ^ q := by
  by_contra! hlt
  obtain ⟨y, hy, z, hz, hyz, hc⟩ := h.exists_edge hq hC hQ hlt
  exact h.not_almost hq hno (hQ hy) hyz hc (ha y hy z hz hyz)

/-- **Robust diversity.** Every full-size subset of `S` has a full-size subset on which patterns
pairwise differ in at least `q⁺` coordinates below `δ`. -/
theorem Coherent.transversal (h : Coherent c q S P δ H) (hq : ℵ₀ ≤ q) (hV : 2 ^ q < #V)
    (hC : #C ≤ q) (hno : ∀ i, ¬ ∃ s, Homogeneous c i s ∧ typeLT s = (succ q).ord + 2)
    {X : Set V} (hX : X ⊆ S) (hXc : #V ≤ #X) :
    ∃ T ⊆ X, #V ≤ #T ∧ ∀ y ∈ T, ∀ z ∈ T, y < z → ¬ Almost c q δ y z := by
  obtain ⟨T, hT, hTc, hfree⟩ := exists_free (isRegular_mk (hq.trans ((cantor q).trans hV).le))
    (Cardinal.ord_cardinalMk (α := V)).symm (fun y => {z | z ∈ S ∧ Almost c q δ y z})
    (fun y => (h.class_small hq hC hno (Q := {z | z ∈ S ∧ Almost c q δ y z}) (fun z hz => hz.1)
      fun a ha b hb _ => ha.2.symm.trans hq hb.2).trans_lt hV) hXc
  exact ⟨T, hT, hTc, fun y hy z hz hyz ha => hfree y hy z hz hyz ⟨hX (hT hz), ha⟩⟩

/-! ### Stationary reflection -/

/-- **Forward degree.** If every stationary subset of `X` spans an `R`-edge, then all but
nonstationarily many `y ∈ X` have stationarily many `R`-successors in `X`. -/
theorem forward_degree (hcof : Order.cof V ≠ ℵ₀) {X : Set V} (R : V → V → Prop)
    (h : ∀ B ⊆ X, IsStationary B → ∃ y ∈ B, ∃ z ∈ B, y < z ∧ R y z) :
    ¬ IsStationary {y | y ∈ X ∧ ¬ IsStationary {z | z ∈ X ∧ y < z ∧ R y z}} := by
  intro hB
  have h1 : ∀ y, ∃ D, IsClub D ∧ (¬ IsStationary {z | z ∈ X ∧ y < z ∧ R y z} →
      Disjoint {z | z ∈ X ∧ y < z ∧ R y z} D) := fun y => by
    by_cases hy : IsStationary {z | z ∈ X ∧ y < z ∧ R y z}
    · exact ⟨univ, .univ, fun hn => absurd hy hn⟩
    · obtain ⟨D, hD, hd⟩ := not_isStationary_iff.1 hy
      exact ⟨D, hD, fun _ => hd⟩
  choose D hD hdisj using h1
  have hdiag := IsClub.diag hcof hD
  obtain ⟨y, hy, z, hz, hyz, hR⟩ := h _ (inter_subset_left.trans fun y hy => by exact hy.1)
    (show IsStationary ({y | y ∈ X ∧ ¬ IsStationary {z | z ∈ X ∧ y < z ∧ R y z}} ∩
      {a | ∀ b < a, a ∈ D b}) from fun D' hD' => by
        have := hB (hdiag.inter hcof hD')
        rwa [← inter_assoc] at this)
  exact disjoint_left.1 (hdisj y hy.1.2) ⟨hz.1.1, hyz, hR⟩ (hz.2 y hyz)

/-- **Tops with stationary degree**, for every colouring with at most `q` colours. For stationary
`X`, all but nonstationarily many `y ∈ X` are the top of a head `s ⊆ X` whose colour is also the
colour of `y` to stationarily many later points of `X`. -/
theorem top_and_degree (hq : ℵ₀ ≤ q) (hV : 2 ^ q < #V) (hC : #C ≤ q) (c : Sym2 V → C) (X : Set V) :
    ¬ IsStationary {y | y ∈ X ∧ ¬ ∃ i s, s ⊆ X ∧ Head c i s y (succ q).ord ∧
      IsStationary {z | z ∈ X ∧ y < z ∧ c s(y, z) = i}} := by
  intro hB
  have hcof := cof_ne hq hV
  let L : V → Set C := fun y => {i | IsStationary {z | z ∈ X ∧ y < z ∧ c s(y, z) = i}}
  set B := {y | y ∈ X ∧ ¬ ∃ i s, s ⊆ X ∧ Head c i s y (succ q).ord ∧
      IsStationary {z | z ∈ X ∧ y < z ∧ c s(y, z) = i}} with hBdef
  have hU : B = ⋃ P : Set C, {y | y ∈ B ∧ L y = P} := by ext y; simp
  rw [hU, isStationary_iUnion_iff hcof (by
    rw [Cardinal.lift_id, Cardinal.lift_id, Order.cof_eq_cardinalMk, mk_set]
    exact (power_le_power_left two_ne_zero hC).trans_lt hV)] at hB
  obtain ⟨P, hP⟩ := hB
  -- a set all of whose edges have colour outside `L` of the lower endpoint is not stationary
  have key : ¬ ∀ A ⊆ {y | y ∈ B ∧ L y = P}, IsStationary A →
      ∃ y ∈ A, ∃ z ∈ A, y < z ∧ c s(y, z) ∉ L y := by
    intro h
    have hdeg := forward_degree hcof (fun y z => c s(y, z) ∉ L y) h
    refine hdeg (hP.mono fun y hy => ⟨hy, fun hst => ?_⟩)
    have hsub : {z | z ∈ {y | y ∈ B ∧ L y = P} ∧ y < z ∧ c s(y, z) ∉ L y} ⊆
        ⋃ i : ((L y)ᶜ : Set C), {z | z ∈ X ∧ y < z ∧ c s(y, z) = i.1} := fun z hz =>
      mem_iUnion.2 ⟨⟨_, hz.2.2⟩, hz.1.1.1, hz.2.1, rfl⟩
    obtain ⟨i, hi⟩ := (isStationary_iUnion_iff hcof (by
      rw [Cardinal.lift_id, Cardinal.lift_id, Order.cof_eq_cardinalMk]
      exact ((mk_set_le _).trans hC).trans_lt ((cantor q).trans hV))).1 (hst.mono hsub)
    exact i.2 hi
  push Not at key
  obtain ⟨A, hA, hAs, hAc⟩ := key
  obtain ⟨i, s, y, hs, hy, hh⟩ := exists_head hq hC c (hV.trans_le (IsStationary.le_mk hAs))
  obtain ⟨x, hx⟩ := Head.nonempty hh
  have h1 := hAc x (hs hx) y hy (hh.2.2 x hx).1
  rw [(hh.2.2 x hx).2, (hA (hs hx)).2, ← (hA hy).2] at h1
  exact (hA hy).1.2 ⟨i, s, fun w hw => (hA (hs hw)).1.1, hh, h1⟩

/-- **Stationary rectangle.** Without a homogeneous set of type `q⁺ + 2`, all but nonstationarily
many `y ∈ X` are the top of a head `s ⊆ X` of some colour `i`, with a cut `b ∈ s` and a stationary
`Z ⊆ X` joined to `y` in colour `i` and not joined in colour `i` to `s` from `b` on. -/
theorem stationary_rectangle (hq : ℵ₀ ≤ q) (hV : 2 ^ q < #V) (hC : #C ≤ q) (c : Sym2 V → C)
    (hno : ∀ i, ¬ ∃ s, Homogeneous c i s ∧ typeLT s = (succ q).ord + 2) (X : Set V) :
    ¬ IsStationary {y | y ∈ X ∧ ¬ ∃ i s b, ∃ Z ⊆ X, s ⊆ X ∧ Head c i s y (succ q).ord ∧ b ∈ s ∧
      IsStationary Z ∧ (∀ z ∈ Z, y < z ∧ c s(y, z) = i) ∧
        ∀ x ∈ s, b ≤ x → ∀ z ∈ Z, c s(x, z) ≠ i} := by
  refine fun hB => top_and_degree hq hV hC c X (hB.mono ?_)
  rintro y ⟨hy, hn⟩
  refine ⟨hy, fun ⟨i, s, hs, hh, hst⟩ => hn ?_⟩
  have hsub : {z | z ∈ X ∧ y < z ∧ c s(y, z) = i} ⊆ ⋃ b : s, {z | (z ∈ X ∧ y < z ∧
      c s(y, z) = i) ∧ ∀ x ∈ s, b.1 ≤ x → c s(x, z) ≠ i} := fun z hz => by
    obtain ⟨b, hb, h⟩ := trace_bounded (isRegular_succ hq) (hno i) hh hz.2.1 hz.2.2
    exact mem_iUnion.2 ⟨⟨b, hb⟩, hz, h⟩
  obtain ⟨b, hb⟩ := (isStationary_iUnion_iff (cof_ne hq hV) (by
    rw [Cardinal.lift_id, Cardinal.lift_id, Order.cof_eq_cardinalMk, Head.mk_eq hh]
    exact (succ_le_of_lt (cantor q)).trans_lt hV)).1 (hst.mono hsub)
  exact ⟨i, s, b.1, _, (fun z hz => by exact hz.1.1), hs, hh, b.2, hb,
    (fun z hz => by exact hz.1.2), fun x hx hbx z hz => by exact hz.2 x hx hbx⟩

end Regular

/-! ### The case `ω₃` -/

theorem two_power_aleph_one (h : GCH) : (2 : Cardinal.{u}) ^ ℵ_ (1 : Ordinal.{u}) = ℵ_ 2 := by
  have := two_power_aleph_nat.{u} h 1
  norm_num at this
  exact this

theorem succ_one : succ (ℵ_ (1 : Ordinal.{u})) = ℵ_ 2 := by rw [succ_aleph, one_add_one_eq_two]
theorem succ_two : succ (ℵ_ (2 : Ordinal.{u})) = ℵ_ 3 := by rw [succ_aleph, two_add_one_eq_three]

instance : IsRegularCardinalOrder (ω_ (3 : Ordinal.{u})).ToType where
  type_lt_le_ord_cof := by
    rw [type_toType, Ordinal.cof_toType, ← ord_aleph, ← succ_two,
      (isRegular_succ (aleph0_le_aleph _)).cof_ord]

/-- **Shape of a counterexample to `ω₃ → (ω₂ + 2)²_ω` under GCH.** -/
theorem omega_three_shape (h : GCH) (hC : #C ≤ ℵ₀) (c : Sym2 (ω_ (3 : Ordinal.{u})).ToType → C)
    (hno : ∀ i, ¬ ∃ s, Homogeneous c i s ∧ typeLT s = ω_ (2 : Ordinal.{u}) + 2) :
    ∃ S P δ H, IsStationary S ∧ (∀ y ∈ S, Order.cof (Iio y) = ℵ_ 1) ∧ P.Nonempty ∧
      Coherent c (ℵ_ 1) S P δ H ∧
      (∀ y ∈ S, ∀ z, y < z → Almost c (ℵ_ 1) δ y z → c s(y, z) ∉ P) ∧
      ∀ X ⊆ S, ℵ_ 3 ≤ #X → ∃ T ⊆ X, ℵ_ 3 ≤ #T ∧
        ∀ y ∈ T, ∀ z ∈ T, y < z → ¬ Almost c (ℵ_ 1) δ y z := by
  have hq : ℵ₀ ≤ ℵ_ (1 : Ordinal.{u}) := aleph0_le_aleph _
  have hW : #(ω_ (3 : Ordinal.{u})).ToType = ℵ_ 3 := by simp
  have hV : 2 ^ ℵ_ (1 : Ordinal.{u}) < #(ω_ (3 : Ordinal.{u})).ToType := by
    rw [two_power_aleph_one h, hW, ← succ_two]; exact lt_succ _
  have h1 : ℵ₀ < ℵ_ (1 : Ordinal.{u}) := aleph0_lt_aleph_one
  have hreg : (ℵ_ (1 : Ordinal.{u})).IsRegular := isRegular_aleph_one
  have hno' : ∀ i, ¬ ∃ s, Homogeneous c i s ∧
      typeLT s = (succ (ℵ_ (1 : Ordinal.{u}))).ord + 2 := by rwa [succ_one, ord_aleph]
  obtain ⟨S, hSE, hS, P, δ, H, hco⟩ := common_cut hq hV (hC.trans hq) c
    (isStationary_cof hreg ((cantor _).trans hV)) fun y hy => by
      rw [show Order.cof (Iio y) = ℵ_ 1 from hy]
      exact ⟨hC.trans_lt h1, (lt_succ _).ne⟩
  refine ⟨S, P, δ, H, hS, hSE, ?_, hco, ?_, ?_⟩
  · obtain ⟨y, -, z, -, -, hc⟩ := hco.exists_edge hq (hC.trans hq) subset_rfl
      (hV.trans_le (IsStationary.le_mk hS))
    exact ⟨_, hc⟩
  · exact fun y hy z hyz ha hc => hco.not_almost hq hno' hy hyz hc ha
  · intro X hX hXc
    have := hco.transversal hq hV (hC.trans hq) hno' hX (by rwa [hW])
    rwa [hW] at this

/-- The stationary rectangle for `ω₃`, allowing up to `ℵ₁` colours. -/
theorem omega_three_stationary_rectangle (h : GCH) (hC : #C ≤ ℵ_ 1)
    (c : Sym2 (ω_ (3 : Ordinal.{u})).ToType → C)
    (hno : ∀ i, ¬ ∃ s, Homogeneous c i s ∧ typeLT s = ω_ (2 : Ordinal.{u}) + 2)
    (X : Set (ω_ (3 : Ordinal.{u})).ToType) :
    ¬ IsStationary {y | y ∈ X ∧ ¬ ∃ i s b, ∃ Z ⊆ X, s ⊆ X ∧ Head c i s y (ω_ 2) ∧ b ∈ s ∧
      IsStationary Z ∧ (∀ z ∈ Z, y < z ∧ c s(y, z) = i) ∧
        ∀ x ∈ s, b ≤ x → ∀ z ∈ Z, c s(x, z) ≠ i} := by
  have hV : 2 ^ ℵ_ (1 : Ordinal.{u}) < #(ω_ (3 : Ordinal.{u})).ToType := by
    rw [two_power_aleph_one h, show #(ω_ (3 : Ordinal.{u})).ToType = ℵ_ 3 by simp, ← succ_two]
    exact lt_succ _
  have := stationary_rectangle (aleph0_le_aleph _) hV hC c
    (by rwa [succ_one, ord_aleph]) X
  rwa [succ_one, ord_aleph] at this

end StationaryPattern

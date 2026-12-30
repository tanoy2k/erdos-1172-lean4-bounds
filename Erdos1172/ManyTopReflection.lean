import Erdos1172.StationaryPatternObstruction
import Erdos1172.ExceptionalSignatureCover

/-! # Many-top reflection (Erdős #1172, thread B, iteration 6)

`V` has regular cardinal type, heads have regular type `k`. A pair `y < z` of colour `i` without an
`i`-homogeneous `k + 2` through it has a *blocker*: a small set of common earlier neighbours to which
no further common neighbour is joined. Pressing blockers down over stationarily many tops proves
`ω₃ → (ω₂ + 2)²` for two colours (known: Baumgartner–Hajnal–Todorčević 1993), and isolates the
premise that is missing for countably many colours. The countable case is not decided here. -/

open Cardinal Ordinal Set Order
universe u
namespace ManyTop
open OrdinalPartition EndpointObstruction StationaryPattern SignatureCover

section Pairs
variable {V C : Type u} [LinearOrder V] [WellFoundedLT V]

/-- **Two tops.** If small sets of common earlier `i`-neighbours of the `i`-edge `y < z` always have
a later common `i`-neighbour joined to them, there is an `i`-homogeneous set of type `k + 2`. -/
theorem two_top {c : Sym2 V → C} {i : C} {k : Cardinal.{u}} {y z : V} (hyz : y < z)
    (hc : c s(y, z) = i)
    (h : ∀ F ⊆ nb c i y ∩ nb c i z, #F < k → ∃ x ∈ nb c i y ∩ nb c i z, F ⊆ nb c i x) :
    ∃ s, Homogeneous c i s ∧ typeLT s = k.ord + 2 := by
  classical
  have hstep : ∀ F : Set V, ∃ x, F ⊆ nb c i y ∩ nb c i z → #F < k →
      x ∈ nb c i y ∩ nb c i z ∧ F ⊆ nb c i x := by
    intro F
    by_cases hF : F ⊆ nb c i y ∩ nb c i z ∧ #F < k
    · obtain ⟨x, hx, h2⟩ := h F hF.1 hF.2
      exact ⟨x, fun _ _ => ⟨hx, h2⟩⟩
    · exact ⟨y, fun a b => absurd ⟨a, b⟩ hF⟩
  choose step hstep using hstep
  let f : k.ord.ToType → V := (wellFounded_lt (α := k.ord.ToType)).fix fun a rec =>
    step {x | ∃ (b : k.ord.ToType) (hb : b < a), rec b hb = x}
  have hf : ∀ a, f a = step (f '' Iio a) := by
    intro a
    have h1 := (wellFounded_lt (α := k.ord.ToType)).fix_eq (fun a rec =>
      step {x | ∃ (b : k.ord.ToType) (hb : b < a), rec b hb = x}) a
    refine h1.trans (congrArg step ?_)
    ext x
    simp only [mem_image, mem_Iio, exists_prop]
    rfl
  have hsmall : ∀ a, #(f '' Iio a) < k := fun a => mk_image_le.trans_lt (by
    simpa using mk_Iio_lt a (by simp))
  have hkey : ∀ a, f a ∈ nb c i y ∩ nb c i z ∧ f '' Iio a ⊆ nb c i (f a) := by
    intro a
    induction a using WellFoundedLT.induction with
    | _ a ih =>
      rw [hf a]
      refine hstep _ ?_ (hsmall a)
      rintro _ ⟨b, hb, rfl⟩
      exact (ih b hb).1
  have hmono : StrictMono f := fun a b hab => ((hkey b).2 ⟨a, hab, rfl⟩).1
  refine endpoint_iff.2 ⟨range f, y, z, ⟨?_, ?_, ?_⟩, hyz, hc, ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    rcases lt_trichotomy a b with h1 | rfl | h1
    · exact ((hkey b).2 ⟨a, h1, rfl⟩).2
    · exact absurd rfl hab
    · change c s(f a, f b) = i
      rw [Sym2.eq_swap]; exact ((hkey a).2 ⟨b, h1, rfl⟩).2
  · exact (hmono.orderIso _).ordinalType_congr.symm.trans (type_toType _)
  · rintro _ ⟨a, rfl⟩; exact (hkey a).1.1
  · rintro _ ⟨a, rfl⟩; exact (hkey a).1.2.2

/-- `F` blocks the pair `y, z` in colour `i`. -/
def Blocks (c : Sym2 V → C) (k : Cardinal.{u}) (i : C) (y z : V) (F : Set V) : Prop :=
  F ⊆ nb c i y ∩ nb c i z ∧ #F < k ∧ ∀ x ∈ nb c i y ∩ nb c i z, ¬ F ⊆ nb c i x

theorem exists_blocker {c : Sym2 V → C} {i : C} {k : Cardinal.{u}}
    (hno : ¬ ∃ s, Homogeneous c i s ∧ typeLT s = k.ord + 2) {y z : V} (hyz : y < z)
    (hc : c s(y, z) = i) : ∃ F, Blocks c k i y z F := by
  by_contra hcon
  refine hno (two_top hyz hc fun F hF hFk => ?_)
  by_contra hx
  push Not at hx
  exact hcon ⟨F, hF, hFk, hx⟩

/-- A large part of a head joined to both ends of an edge gives type `k + 2`. -/
theorem of_large_trace {c : Sym2 V → C} {i : C} {k : Cardinal.{u}} {y z : V} {H : Set V}
    (hH : Homogeneous c i H) (hk : k ≤ #H) (hy : H ⊆ nb c i y) (hz : H ⊆ nb c i z) (hyz : y < z)
    (hc : c s(y, z) = i) : ∃ s, Homogeneous c i s ∧ typeLT s = k.ord + 2 := by
  obtain ⟨T, hT, ht⟩ := exists_subset_type_eq (s := H) (β := k.ord) (by
    rw [ord_le, card_type]; exact hk)
  exact endpoint_iff.2 ⟨T, y, z, ⟨hH.subset hT, ht, fun x hx => hy (hT hx)⟩, hyz, hc,
    fun x hx => (hz (hT hx)).2⟩

end Pairs

section Stationary
variable {V C : Type u} [LinearOrder V] [WellFoundedLT V] [IsRegularCardinalOrder V]
  {c : Sym2 V → C} {k q : Cardinal.{u}}

/-- `Y` separates colours: no point of `Y` is joined in one colour to a large set of `Y` that is
homogeneous in a different colour. -/
def Separates (c : Sym2 V → C) (k : Cardinal.{u}) (i j : C) (Y : Set V) : Prop :=
  ∀ y ∈ Y, ¬ ∃ H ⊆ nb c i y ∩ Y, Homogeneous c j H ∧ k ≤ #H

theorem Separates.mono {i j : C} {Y Y' : Set V} (h : Separates c k i j Y) (hY : Y' ⊆ Y) :
    Separates c k i j Y' :=
  fun y hy ⟨H, h1, h2⟩ => h y (hY hy) ⟨H, fun _ hx => ⟨(h1 hx).1, hY (h1 hx).2⟩, h2⟩

/-- **Uniform complete rectangles.** In colour `i` without homogeneous `k + 2`, let stationarily
many `y ∈ W` have stationary `i`-degree in `W`. Then one blocker `F` serves a stationary `Y ⊆ W`:
`F` is `i`-joined to `Y`, and each `y ∈ Y` has a stationary `Z ⊆ W` of later `i`-neighbours to which
no `i`-neighbour of `y` in `Y` is `i`-joined. Any number of colours. -/
theorem uniform_rectangles (hV : ℵ₀ < #V) (hk : ℵ₀ ≤ k)
    (hS : ∀ b : V, #{F : Set V // F ⊆ Iio b ∧ #F < k} < #V) {i : C}
    (hno : ¬ ∃ s, Homogeneous c i s ∧ typeLT s = k.ord + 2) {W : Set V}
    (hW : ∀ y ∈ W, k ≤ Order.cof (Iio y))
    (hdeg : IsStationary {y | y ∈ W ∧ IsStationary {z | z ∈ W ∧ y < z ∧ c s(y, z) = i}}) :
    ∃ Y ⊆ W, IsStationary Y ∧ ∃ F : Set V, #F < k ∧ (∀ y ∈ Y, F ⊆ nb c i y) ∧
      ∀ y ∈ Y, ∃ Z ⊆ W, IsStationary Z ∧ (∀ z ∈ Z, y < z ∧ c s(y, z) = i) ∧
        ∀ x ∈ Y, x ∈ nb c i y → ∀ z ∈ Z, c s(x, z) ≠ i := by
  classical
  set G := {y | y ∈ W ∧ IsStationary {z | z ∈ W ∧ y < z ∧ c s(y, z) = i}} with hG
  have h0 : ∀ b : V, (∅ : Set V) ⊆ Iio b ∧ #(∅ : Set V) < k := fun b =>
    ⟨empty_subset _, by simpa using aleph0_pos.trans_le hk⟩
  -- one blocker for stationarily many tops, for each y
  have h1 : ∀ y, ∃ F : Set V, y ∈ G → F ⊆ nb c i y ∧ #F < k ∧
      IsStationary {z | z ∈ W ∧ y < z ∧ c s(y, z) = i ∧ Blocks c k i y z F} := by
    intro y
    by_cases hy : y ∈ G
    swap; · exact ⟨∅, fun h => absurd h hy⟩
    have h2 : ∀ z, ∃ F, y < z → c s(y, z) = i → Blocks c k i y z F := fun z => by
      by_cases hz : y < z ∧ c s(y, z) = i
      · obtain ⟨F, hF⟩ := exists_blocker hno hz.1 hz.2
        exact ⟨F, fun _ _ => hF⟩
      · exact ⟨∅, fun a b => absurd ⟨a, b⟩ hz⟩
    choose B hB using h2
    let g : V → {F : Set V // F ⊆ Iio y ∧ #F < k} := fun z =>
      if h : B z ⊆ Iio y ∧ #(B z) < k then ⟨B z, h⟩ else ⟨∅, h0 y⟩
    obtain ⟨F, hF⟩ := exists_stationary_fibre hV hy.2 (hS y) g
    have h3 : ∀ z ∈ {z | z ∈ W ∧ y < z ∧ c s(y, z) = i} ∩ g ⁻¹' {F}, Blocks c k i y z F.1 := by
      rintro z ⟨⟨-, hyz, hc⟩, hz⟩
      have hb := hB z hyz hc
      have hcond : B z ⊆ Iio y ∧ #(B z) < k := ⟨fun x hx => (hb.1 hx).1.1, hb.2.1⟩
      have hz : g z = F := hz
      rw [← hz]
      simpa only [g, dite_eq_left hcond] using hb
    obtain ⟨z, hz⟩ := hF.nonempty
    exact ⟨F.1, fun _ => ⟨fun x hx => ((h3 z hz).1 hx).1, F.2.2,
      hF.mono fun z hz => ⟨hz.1.1, hz.1.2.1, hz.1.2.2, h3 z hz⟩⟩⟩
  choose F hF using h1
  -- press the blockers down
  have h2 : ∀ y, ∃ b, y ∈ G → b < y ∧ F y ⊆ Iio b := by
    intro y
    by_cases hy : y ∈ G
    swap; · exact ⟨y, fun h => absurd h hy⟩
    obtain ⟨b, hb, h⟩ := exists_common_cut (ι := F y) ((hF y hy).2.1.trans_le (hW y hy.1))
      (fun x => x.1) fun x => ((hF y hy).1 x.2).1
    exact ⟨b, fun _ => ⟨hb, fun x hx => h ⟨x, hx⟩⟩⟩
  choose f hf using h2
  obtain ⟨b, hb⟩ := exists_isStationary_preimage_singleton
    (by rw [Order.cof_eq_cardinalMk]; exact hV.ne') hdeg (fun y hy => (hf y hy).1)
  let g : V → {F : Set V // F ⊆ Iio b ∧ #F < k} := fun y =>
    if h : F y ⊆ Iio b ∧ #(F y) < k then ⟨F y, h⟩ else ⟨∅, h0 b⟩
  obtain ⟨E, hE⟩ := exists_stationary_fibre hV hb (hS b) g
  have h3 : ∀ y ∈ G ∩ f ⁻¹' {b} ∩ g ⁻¹' {E}, y ∈ G ∧ F y = E.1 := by
    rintro y ⟨⟨hy, hyb⟩, hyE⟩
    have hyb : f y = b := hyb
    have hyE : g y = E := hyE
    have hcond : F y ⊆ Iio b ∧ #(F y) < k := ⟨hyb ▸ (hf y hy).2, (hF y hy).2.1⟩
    refine ⟨hy, ?_⟩
    rw [← hyE]
    simp only [g, dite_eq_left hcond]
  refine ⟨G ∩ f ⁻¹' {b} ∩ g ⁻¹' {E}, fun y hy => (h3 y hy).1.1, hE, E.1, E.2.2, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨h4, h5⟩ := h3 y hy
    exact h5 ▸ (hF y h4).1
  · obtain ⟨h4, h5⟩ := h3 y hy
    refine ⟨{z | z ∈ W ∧ y < z ∧ c s(y, z) = i ∧ Blocks c k i y z (F y)}, fun z hz => hz.1,
      (hF y h4).2.2, fun z hz => ⟨hz.2.1, hz.2.2.1⟩, ?_⟩
    intro x hx hxy z hz hxz
    obtain ⟨h6, h7⟩ := h3 x hx
    refine hz.2.2.2.2.2 x ⟨hxy, hxy.1.trans hz.2.1, hxz⟩ ?_
    rw [h5, ← h7]
    exact (hF x h6).1

/-- A stationary set carries every type `k + 2` with `k < #V`. -/
theorem exists_edge_ne (hV : ℵ₀ < #V) (hkV : k < #V) {j : C}
    (hno : ¬ ∃ s, Homogeneous c j s ∧ typeLT s = k.ord + 2) {W : Set V} (hW : IsStationary W) :
    ∃ y ∈ W, ∃ z ∈ W, y < z ∧ c s(y, z) ≠ j := by
  by_contra hcon
  push Not at hcon
  have hhom : Homogeneous c j W := by
    intro x hx z hz hxz
    rcases lt_or_gt_of_ne hxz with h | h
    · exact hcon x hx z hz h
    · rw [Sym2.eq_swap]; exact hcon z hz x hx h
  have h1 : k.ord + 2 ≤ typeLT W := by
    have h2 : (k.ord + 2).card < #W := by
      refine lt_of_lt_of_le ?_ (mk_of_isStationary hW)
      rw [card_add, card_ord]
      exact add_lt_of_lt hV.le hkV (by simpa using (natCast_lt_aleph0 (n := 2)).trans hV)
    exact ((lt_ord.2 h2).trans_le (ord_le_type (α := W) (· < ·))).le
  obtain ⟨T, hT, ht⟩ := exists_subset_type_eq h1
  exact hno ⟨T, hhom.subset hT, ht⟩

/-- **Separation for two colours.** The only use of the palette being `{i, j}` is that a pair not of
colour `i` has colour `j`. -/
theorem exists_separates (hV : ℵ₀ < #V) (hk : ℵ₀ ≤ k) (hkV : k < #V)
    (hS : ∀ b : V, #{F : Set V // F ⊆ Iio b ∧ #F < k} < #V) {i j : C} (hij : ∀ a, a ≠ i → a = j)
    (hij' : ∀ a, a ≠ j → a = i)
    (hno : ∀ i, ¬ ∃ s, Homogeneous c i s ∧ typeLT s = k.ord + 2) {W : Set V}
    (hW : ∀ y ∈ W, k ≤ Order.cof (Iio y)) (hWs : IsStationary W) :
    ∃ Y ⊆ W, IsStationary Y ∧ Separates c k i j Y := by
  have hcof : Order.cof V ≠ ℵ₀ := by rw [Order.cof_eq_cardinalMk]; exact hV.ne'
  have hdeg : IsStationary {y | y ∈ W ∧ IsStationary {z | z ∈ W ∧ y < z ∧ c s(y, z) = i}} := by
    have h1 := forward_degree hcof (X := W) (fun y z => c s(y, z) = i) fun B _ hB => by
      obtain ⟨y, hy, z, hz, hyz, h⟩ := exists_edge_ne hV hkV (hno j) hB
      exact ⟨y, hy, z, hz, hyz, hij' _ h⟩
    by_contra hcon
    refine (isStationary_union_iff hcof).not.2 (not_or.2 ⟨hcon, h1⟩) (hWs.mono fun y hy => ?_)
    by_cases h : IsStationary {z | z ∈ W ∧ y < z ∧ c s(y, z) = i}
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr ⟨hy, h⟩
  obtain ⟨Y, hYW, hY, F, -, -, hZ⟩ := uniform_rectangles hV hk hS (hno i) hW hdeg
  refine ⟨Y, hYW, hY, fun y hy ⟨H, hH, hhom, hHk⟩ => ?_⟩
  obtain ⟨Z, -, hZs, hyZ, hne⟩ := hZ y hy
  obtain ⟨z, hz, z', hz', hzz, h⟩ := exists_edge_ne hV hkV (hno i) hZs
  have h1 : ∀ w ∈ Z, H ⊆ nb c j w := fun w hw x hx =>
    ⟨(hH hx).1.1.trans (hyZ w hw).1, hij _ (hne x (hH hx).2 (hH hx).1 w hw)⟩
  exact hno j (of_large_trace hhom hHk (h1 z hz) (h1 z' hz') hzz (hij _ h))

/-- **Conditional theorem for any palette of size at most `q`.** One stationary set separating all
pairs of distinct colours yields a homogeneous set of type `q⁺ + 2`. -/
theorem homogeneous_of_separates (hq : ℵ₀ ≤ q) (hV : 2 ^ q < #V) (hC : #C ≤ q) {Y : Set V}
    (hY : IsStationary Y) (h : ∀ i j, i ≠ j → Separates c (succ q) i j Y) :
    ∃ i s, Homogeneous c i s ∧ typeLT s = (succ q).ord + 2 := by
  have h1 := top_and_degree hq hV hC c Y
  obtain ⟨y, hy, i, s, hs, hh, hst⟩ : ∃ y ∈ Y, ∃ i s, s ⊆ Y ∧ Head c i s y (succ q).ord ∧
      IsStationary {z | z ∈ Y ∧ y < z ∧ c s(y, z) = i} := by
    by_contra hcon
    exact h1 (hY.mono fun y hy => ⟨hy, fun hn => hcon ⟨y, hy, hn⟩⟩)
  obtain ⟨z, hz, hyz, hc⟩ := hst.nonempty
  have hsm : ∀ a, a ≠ i → #{x ∈ s | c s(x, z) = a} < succ q := by
    intro a ha
    by_contra hcon
    exact h a i ha z hz ⟨{x ∈ s | c s(x, z) = a}, fun x hx => ⟨⟨(hh.2.2 x hx.1).1.trans hyz, hx.2⟩,
      hs hx.1⟩, hh.1.subset fun x hx => hx.1, not_lt.1 hcon⟩
  have hbig : succ q ≤ #{x ∈ s | c s(x, z) = i} := by
    by_contra hcon
    have h2 : #(⋃ a : C, {x ∈ s | c s(x, z) = a} : Set V) < succ q :=
      (card_iUnion_lt_iff_forall_of_isRegular (isRegular_succ hq) (lt_succ_iff.2 hC)).2 fun a => by
        by_cases ha : a = i
        · rw [ha]; exact not_le.1 hcon
        · exact hsm a ha
    have h3 : s ⊆ ⋃ a : C, {x ∈ s | c s(x, z) = a} := fun x hx => mem_iUnion.2 ⟨_, hx, rfl⟩
    exact absurd ((StationaryPattern.Head.mk_eq hh).ge.trans (mk_le_mk_of_subset h3)) (not_le.2 h2)
  exact ⟨i, of_large_trace (H := {x ∈ s | c s(x, z) = i}) (hh.1.subset fun x hx => hx.1) hbig (fun x hx => hh.2.2 x hx.1)
    (fun x hx => ⟨(hh.2.2 x hx.1).1.trans hyz, hx.2⟩) hyz hc⟩

/-- **Mixed heads are unavoidable in a counterexample** (any palette of size at most `q`). -/
theorem exists_mixed_head (hq : ℵ₀ ≤ q) (hV : 2 ^ q < #V) (hC : #C ≤ q)
    (hno : ∀ i, ¬ ∃ s, Homogeneous c i s ∧ typeLT s = (succ q).ord + 2) {Y : Set V}
    (hY : IsStationary Y) : ∃ i j, i ≠ j ∧ ∃ y ∈ Y, ∃ H ⊆ nb c i y ∩ Y,
      Homogeneous c j H ∧ succ q ≤ #H := by
  by_contra hcon
  obtain ⟨i, h⟩ := homogeneous_of_separates hq hV hC hY fun i j hij y hy ⟨H, h⟩ =>
    hcon ⟨i, j, hij, y, hy, H, h⟩
  exact hno i h

/-- **Two colours**, `q` infinite, `(2^q)⁺`-like source. -/
theorem two_colours (hq : ℵ₀ ≤ q) (hV : 2 ^ q < #V)
    (hS : ∀ b : V, #{F : Set V // F ⊆ Iio b ∧ #F < succ q} < #V) (hC : #C ≤ q) {i j : C}
    (hij : ∀ a, a = i ∨ a = j) :
    ∃ i s, Homogeneous c i s ∧ typeLT s = (succ q).ord + 2 := by
  by_contra hcon
  have hno : ∀ i, ¬ ∃ s, Homogeneous c i s ∧ typeLT s = (succ q).ord + 2 := fun i h => hcon ⟨i, h⟩
  have hkV : succ q < #V := (succ_le_of_lt (cantor q)).trans_lt hV
  have hV0 : ℵ₀ < #V := (hq.trans (le_succ q)).trans_lt hkV
  have hq1 := hq.trans (le_succ q)
  obtain ⟨Y, hY, hYs, h1⟩ := exists_separates hV0 hq1 hkV hS
    (fun a ha => (hij a).resolve_left ha) (fun a ha => (hij a).resolve_right ha) hno
    (W := {y : V | Order.cof (Iio y) = succ q}) (fun y hy => le_of_eq (Eq.symm hy))
    (StationaryPattern.isStationary_cof (isRegular_succ hq) hkV)
  obtain ⟨Z, hZ, hZs, h2⟩ := exists_separates hV0 hq1 hkV hS
    (fun a ha => (hij a).resolve_right ha) (fun a ha => (hij a).resolve_left ha) hno
    (W := Y) (fun y hy => le_of_eq (Eq.symm (hY hy))) hYs
  refine hcon (homogeneous_of_separates hq hV hC hZs fun a b hab => ?_)
  rcases hij a with rfl | rfl <;> rcases hij b with rfl | rfl
  · exact absurd rfl hab
  · exact h1.mono hZ
  · exact h2
  · exact absurd rfl hab

end Stationary

section Instances

theorem regularOrder {m : Cardinal.{u}} (hm : m.IsRegular) :
    IsRegularCardinalOrder m.ord.ToType where
  type_lt_le_ord_cof := by
    rw [type_toType, Ordinal.cof_toType, hm.cof_ord]

/-- **ZFC, two colours:** `(2^q)⁺ → (q⁺ + 2)²₂` for infinite `q`. Known (Baumgartner–Hajnal–Todorčević
1993, Theorem 3.1, for finitely many colours); proved here without using it. -/
theorem arrow_two {q : Cardinal.{u}} (hq : ℵ₀ ≤ q) :
    Arrow (succ ((2 : Cardinal.{u}) ^ q)).ord ((succ q).ord + 2) (ULift.{u} Bool) := by
  intro c
  have h0 : ℵ₀ ≤ (2 : Cardinal.{u}) ^ q := hq.trans (cantor q).le
  have := regularOrder (isRegular_succ h0)
  have hX : #(succ ((2 : Cardinal.{u}) ^ q)).ord.ToType = succ (2 ^ q) := mk_ord_toType _
  have hC : #(ULift.{u} Bool) ≤ q := mk_le_aleph0.trans hq
  have hm : ((2 : Cardinal.{u}) ^ q) ^ q = 2 ^ q := by rw [← power_mul, mul_eq_self hq]
  refine two_colours hq (by rw [hX]; exact lt_succ _) (fun b => ?_) hC (i := ⟨true⟩) (j := ⟨false⟩)
    (by rintro ⟨_ | _⟩ <;> simp)
  have h1 := signature_lt (C := PUnit.{u+1}) hq
    ((natCast_le_aleph0 (n := 2)).trans h0) hX hm (by simpa using one_lt_aleph0.le.trans hq) b
  refine (mk_le_of_injective (f := fun F _ => F) fun a b h => congrFun h PUnit.unit).trans_lt h1

/-- GCH: `ω₃ → (ω₂ + 2, ω₂ + 2)²`. -/
theorem omega_three_two (h : GCH) : OrdinalRamsey.{u} (ω_ 3) (ω_ 2 + 2) (ω_ 2 + 2) := by
  have h1 := (arrow_two.{u} (aleph0_le_aleph 1)).ordinalRamsey le_rfl le_rfl
  rwa [two_power_aleph_one h, succ_two, succ_one, ord_aleph, ord_aleph] at h1

/-- GCH: `ω₂ → (ω₁ + 2, ω₁ + 2)²`. Weaker than Part 3. -/
theorem omega_two_two (h : GCH) : OrdinalRamsey.{u} (ω_ 2) (ω_ 1 + 2) (ω_ 1 + 2) := by
  have h1 := (arrow_two.{u} (q := ℵ_ (0 : Ordinal.{u})) (aleph0_le_aleph 0)).ordinalRamsey le_rfl le_rfl
  have h2 : (2 : Cardinal.{u}) ^ ℵ_ (0 : Ordinal.{u}) = ℵ_ 1 := by
    have := two_power_aleph_nat.{u} h 0
    norm_num at this
    simpa using this
  rwa [h2, succ_one, show succ (ℵ_ (0 : Ordinal.{u})) = ℵ_ 1 by rw [succ_aleph, zero_add],
    ord_aleph, ord_aleph] at h1

/-- **The missing premise at `ω₃`, up to `ℵ₁` colours.** GCH plus one stationary separating set gives
a homogeneous `ω₂ + 2`. The premise is not proved here for three or more colours. -/
theorem omega_three_of_separates (h : GCH) {C : Type u} (hC : #C ≤ ℵ_ 1)
    (c : Sym2 (ω_ (3 : Ordinal.{u})).ToType → C) {Y : Set (ω_ (3 : Ordinal.{u})).ToType}
    (hY : IsStationary Y) (hs : ∀ i j, i ≠ j → Separates c (ℵ_ 2) i j Y) :
    ∃ i s, Homogeneous c i s ∧ typeLT s = ω_ (2 : Ordinal.{u}) + 2 := by
  have hV : 2 ^ ℵ_ (1 : Ordinal.{u}) < #(ω_ (3 : Ordinal.{u})).ToType := by
    rw [two_power_aleph_one h, show #(ω_ (3 : Ordinal.{u})).ToType = ℵ_ 3 by simp, ← succ_two]
    exact lt_succ _
  have := homogeneous_of_separates (c := c) (aleph0_le_aleph 1) hV hC hY (by rwa [succ_one])
  rwa [succ_one, ord_aleph] at this

end Instances
end ManyTop

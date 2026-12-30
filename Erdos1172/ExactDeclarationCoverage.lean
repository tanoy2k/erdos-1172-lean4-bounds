import Erdos1172.OrdinalExtensionTheorem
import Erdos1172.ManyTopReflection

/-!
# Exact Formal Conjectures declarations for Erdős #1172 (thread A, iteration 7)

* Part 1: proved in `Erdos1172.OrdinalPartition` as `Erdos1172.erdos_1172.part1`; not repeated here.
* Part 2: `Erdos1172.erdos_1172.part2`, proved below at the upstream statement. No hypothesis besides
  GCH. The relation is not new: tokengr1nder proved it in Lean in November 2026, and D. Seijo gave
  the short argument formalized in `Erdos1172.OrdinalExtensionTheorem`.
* Part 3: only `part3_of_base`, a reduction to `ω₂ → (ω₁ ^ (ω + 2), ω₁ + 2)²`, which is a case of
  Baumgartner–Hajnal–Todorčević 1993, Theorem 4.1, and is not proved here.
-/

open Cardinal Ordinal Set
universe u

namespace ExtensionTheorem
open TailCalculus OrdinalPartition

/-- Fewer than `λ` small subsets of an initial segment, for `λ = m⁺`, `κ = q⁺` and `m ^ q = m`. -/
theorem mk_small_subsets {X : Type u} [LinearOrder X] [WellFoundedLT X] [IsRegularCardinalOrder X]
    {q m : Cardinal.{u}} (hq : ℵ₀ ≤ q) (h2 : 2 ≤ m) (hX : #X = Order.succ m) (hm : m ^ q = m)
    (b : X) : #{F : Set X // F ⊆ Iio b ∧ #F < Order.succ q} < #X := by
  have h1 := SignatureCover.signature_lt (C := PUnit.{u+1}) hq h2 hX hm
    (by simpa using one_lt_aleph0.le.trans hq) b
  exact (mk_le_of_injective (f := fun F _ => F) fun a b h => congrFun h PUnit.unit).trans_lt h1

/-- The extension theorem as a statement about `OrdinalRamsey`, for `λ = m⁺`, `κ = q⁺`. -/
theorem ordinalRamsey_extension {q m θ : Cardinal.{u}} (hq : ℵ₀ ≤ q) (hqm : q < m)
    (hm : m ^ q = m) (hθ0 : ℵ₀ ≤ θ) (hθ : θ ≤ Order.succ q) {ρ μ ν : Ordinal.{u}} (hμ0 : 0 < μ)
    (hμρ : μ ≤ ρ) (hρ : ρ.card ≤ m) (hμθ : μ.card < θ) (hνθ : ν.card < θ)
    (hμν : μ.card ^ ν.card < θ) (hI : Indivisible (Order.succ m).ord.ToType ρ θ)
    (hbase : _root_.OrdinalRamsey (Order.succ m).ord ρ ((Order.succ q).ord + ν)) :
    _root_.OrdinalRamsey (Order.succ m).ord (ρ + μ) ((Order.succ q).ord + ν) := by
  intro red blue hc
  obtain rfl : blue = redᶜ := hc.compl_eq.symm
  have hm0 : ℵ₀ ≤ m := hq.trans hqm.le
  have := ManyTop.regularOrder (isRegular_succ hm0)
  have hX : #(Order.succ m).ord.ToType = Order.succ m := mk_ord_toType _
  have h := extension (G := red) (κ := Order.succ q) (θ := θ) (ρ := ρ) (μ := μ) (ν := ν)
    (by rw [hX]; exact hm0.trans_lt (Order.lt_succ _)) (isRegular_succ hq)
    (by rw [hX]; exact Order.succ_lt_succ hqm)
    (mk_small_subsets hq ((natCast_le_aleph0 (n := 2)).trans hm0) hX hm) hθ0 hθ hμ0 hμρ
    (by rw [hX]; exact Order.lt_succ_of_le hρ) hμθ hνθ hμν hI fun E hE =>
      TailCalculus.OrdinalRamsey.on_subset hbase red
        (by rw [ord_le, tp, card_type]; exact hX.ge.trans hE)
  exact h.imp (fun ⟨S, _, hS⟩ => ⟨S, hS⟩) fun ⟨S, _, hS⟩ => ⟨S, hS⟩

/-- Asymmetric Erdős–Rado in the form needed as base relation: `m⁺ → (q⁺, m⁺)²` when `m ^ q = m`. -/
theorem base_erdos_rado {q m : Cardinal.{u}} (hq : ℵ₀ ≤ q) (hqm : q < m) (hm : m ^ q = m)
    {σ : Ordinal.{u}} (hσ : σ ≤ (Order.succ m).ord) :
    _root_.OrdinalRamsey (Order.succ m).ord (Order.succ q).ord σ := by
  intro red blue hc
  obtain rfl : blue = redᶜ := hc.compl_eq.symm
  rcases TailCalculus.erdos_rado hq hqm hm.le (type_toType _) red univ
    (by rw [tp, ord_le, card_type, mk_univ, mk_ord_toType]) with ⟨S, -, hS, ht⟩ | ⟨S, -, hS, ht⟩
  · obtain ⟨T, hT, h⟩ := exists_subset_tp S (a := (Order.succ q).ord) (by
      rw [ht]; exact le_self_add)
    exact Or.inl ⟨T, hS.subset hT, h⟩
  · obtain ⟨T, hT, h⟩ := exists_subset_tp S (a := σ) (by rw [ht]; exact hσ)
    exact Or.inr ⟨T, hS.subset hT, h⟩

/-- **`m⁺ → (q⁺ + μ, q⁺ + ν)²`** for `q < m = m ^ q`, `0 < μ < q⁺`, `|ν| ≤ q` and
`|μ| ^ |ν| ≤ q`. -/
theorem ordinalRamsey_tails {q m : Cardinal.{u}} (hq : ℵ₀ ≤ q) (hqm : q < m) (hm : m ^ q = m)
    {μ ν : Ordinal.{u}} (hμ0 : 0 < μ) (hμ : μ.card ≤ q) (hν : ν.card ≤ q)
    (hμν : μ.card ^ ν.card ≤ q) : _root_.OrdinalRamsey (Order.succ m).ord
      ((Order.succ q).ord + μ) ((Order.succ q).ord + ν) := by
  have hsm : Order.succ q ≤ m := Order.succ_le_of_lt hqm
  refine ordinalRamsey_extension hq hqm hm (hq.trans (Order.le_succ q)) le_rfl hμ0 ?_
    (by rw [card_ord]; exact hsm) (Order.lt_succ_of_le hμ) (Order.lt_succ_of_le hν)
    (Order.lt_succ_of_le hμν) (indivisible_ord (isRegular_succ hq)) (base_erdos_rado hq hqm hm ?_)
  · exact (lt_ord.2 (Order.lt_succ_of_le hμ)).le
  · refine (lt_ord.2 ?_).le
    rw [card_add, card_ord]
    exact add_lt_of_lt ((hq.trans hqm.le).trans (Order.le_succ m)) (Order.succ_lt_succ hqm)
      (Order.lt_succ_of_le (hν.trans hqm.le))

theorem gch_arith (h : Cardinal.GCH) :
    (2 : Cardinal.{u}) ^ ℵ₀ = ℵ_ 1 ∧ (2 : Cardinal.{u}) ^ ℵ_ (1 : Ordinal.{u}) = ℵ_ 2 := by
  constructor
  · simpa using two_power_aleph_nat.{u} h 0
  · exact StationaryPattern.two_power_aleph_one h

theorem succ_aleph0 : Order.succ ℵ₀ = ℵ_ (1 : Ordinal.{u}) := by
  rw [← aleph_zero, Cardinal.succ_aleph, zero_add]

/-- `ω₁ ^ (ω + 2)` is a power of `ω`, hence finitely indivisible. -/
theorem indivisible_part3 {X : Type u} [LinearOrder X] [WellFoundedLT X] :
    Indivisible X (ω_ 1 ^ (ω + 2 : Ordinal.{u})) ℵ₀ := by
  rcases isPrincipal_add_iff_zero_or_omega0_opow.1 (isPrincipal_add_omega (1 : Ordinal.{u}))
    with h | ⟨e, he⟩
  · exact absurd h (omega_pos 1).ne'
  · rw [← he]
    change Indivisible X ((ω ^ e) ^ (ω + 2 : Ordinal.{u})) ℵ₀
    rw [← opow_mul]
    exact indivisible_opow _

/-- **Reduction of Part 3** to one base relation, `ω₂ → (ω₁ ^ (ω + 2), ω₁ + 2)²`. The base relation
is a hypothesis here. It follows from Baumgartner–Hajnal–Todorčević 1993, Theorem 4.1. -/
theorem part3_of_base (h : Cardinal.GCH)
    (hbase : _root_.OrdinalRamsey (ω_ 2) (ω_ 1 ^ (ω + 2 : Ordinal.{u})) (ω_ 1 + 2)) :
    _root_.OrdinalRamsey (ω_ 2) (ω_ 1 ^ (ω + 2 : Ordinal.{u}) + 2) (ω_ 1 + 2) := by
  obtain ⟨h0, -⟩ := gch_arith.{u} h
  have e2 : (Order.succ (ℵ_ (1 : Ordinal.{u}))).ord = ω_ 2 := by
    rw [StationaryPattern.succ_one, ord_aleph]
  have e1 : (Order.succ (ℵ₀ : Cardinal.{u})).ord = ω_ 1 := by rw [succ_aleph0, ord_aleph]
  have c2 : (2 : Ordinal.{u}).card = 2 := card_ofNat 2
  have hlt : ∀ n : ℕ, (n : Cardinal.{u}) < ℵ₀ := fun n => natCast_lt_aleph0
  have h2 : (2 : Ordinal.{u}).card < ℵ₀ := by rw [c2]; exact_mod_cast hlt 2
  have h1 : 1 < ω_ (1 : Ordinal.{u}) := one_lt_omega0.trans_le (omega0_le_omega _)
  have := ordinalRamsey_extension (q := ℵ₀) (m := ℵ_ 1) (θ := ℵ₀)
    (ρ := ω_ 1 ^ (ω + 2 : Ordinal.{u})) (μ := 2) (ν := 2) le_rfl aleph0_lt_aleph_one
    (by rw [← h0, ← power_mul, mul_eq_self le_rfl]) le_rfl (Order.le_succ _) two_pos ?_ ?_
    h2 h2 (power_lt_aleph0 h2 h2) indivisible_part3 (by rwa [e2, e1])
  · rwa [e2, e1] at this
  · refine le_trans ?_ (right_le_opow _ h1)
    exact le_add_self
  · refine (card_opow_le _ _).trans (max_le (aleph0_le_aleph _) (max_le ?_ ?_))
    · rw [card_omega]
    · rw [card_add, card_omega0, c2]
      exact (add_le_aleph0.2 ⟨le_rfl, by exact_mod_cast (hlt 2).le⟩).trans (aleph0_le_aleph _)

end ExtensionTheorem

namespace Erdos1172
open ExtensionTheorem OrdinalPartition

/-- **Erdős Problem 1172, Part 2**, exactly as stated upstream. -/
theorem erdos_1172.part2 :
    GCH → OrdinalRamsey (ω_ 3) (ω_ 2 + ω_ 1) (ω_ 2 + ω) := by
  intro h
  obtain ⟨h0, h1⟩ := gch_arith h
  have h12 : ℵ_ 1 < ℵ_ 2 := by rw [← StationaryPattern.succ_one]; exact Order.lt_succ _
  have hm : ℵ_ 2 ^ ℵ_ 1 = ℵ_ 2 := by
    rw [← h1, ← power_mul, mul_eq_self (aleph0_le_aleph 1)]
  have := ordinalRamsey_tails (aleph0_le_aleph 1) h12 hm (μ := ω_ 1) (ν := ω) (omega_pos 1)
    (by rw [card_omega]) (by rw [card_omega0]; exact aleph0_le_aleph 1)
    (by rw [card_omega, card_omega0, ← h0, ← power_mul, mul_eq_self le_rfl])
  rwa [StationaryPattern.succ_one, StationaryPattern.succ_two, ord_aleph, ord_aleph] at this

end Erdos1172

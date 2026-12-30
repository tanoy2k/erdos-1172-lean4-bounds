/-
Ordinal partition relations: the Erdős–Rado theorem for pairs, and Erdős Problem 1172, Part 1.

The definition bodies of `OrdinalRamsey` and `Cardinal.GCH` are copied verbatim (docstrings
shortened) from google-deepmind/formal-conjectures
(commit 384a0d0e79b08027ae992a3feda8fa75c794806a),
Copyright 2026 The Formal Conjectures Authors, Apache License 2.0.

Provenance. Part 1 was already proved in Lean upstream, in
google-deepmind/formal-conjectures issue #13081 (W. Mitchell), which adapts the `κ = ℵ₀`
proof of PR #12440 (@ronak14p). The proof of `erdos_rado` below follows their
maximal-clique / `WType`-decoding argument; the change here is that it is carried out for an
arbitrary infinite `κ` and an arbitrary palette of at most `κ` colours, without GCH.
No priority is claimed for Part 1: other public Lean proofs of it (and of Parts 2 and 3, which
are not treated here) are tokengr1nder/Erdos1172 and palmentropyc/erdos-1172.
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.W.Cardinal
import Mathlib.Order.Preorder.Chain
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.Tactic

open Cardinal Ordinal

universe u

/-! ### Upstream definitions -/

/--
`OrdinalRamsey α β γ` asserts the ordinal Ramsey property `α → (β, γ)²`.
-/
def OrdinalRamsey (α β γ : Ordinal.{u}) : Prop :=
  ∀ red blue : SimpleGraph α.ToType, IsCompl red blue →
    (∃ s, red.IsClique s ∧ typeLT s = β) ∨
    (∃ s, blue.IsClique s ∧ typeLT s = γ)

/-- The **Generalized Continuum Hypothesis**. -/
def Cardinal.GCH : Prop := ∀ o : Ordinal.{0}, (2 : Cardinal.{0}) ^ ℵ_ o = ℵ_ (Order.succ o)

namespace OrdinalPartition

/-! ### Transport lemmas -/

/-- A set of order type at least `β` has a subset of order type exactly `β`. -/
theorem exists_subset_type_eq {V : Type u} [LinearOrder V] [WellFoundedLT V] {s : Set V}
    {β : Ordinal.{u}} (h : β ≤ typeLT s) : ∃ t ⊆ s, typeLT t = β := by
  obtain ⟨g⟩ := type_le_iff'.mp ((type_toType β).le.trans h)
  have hg : StrictMono (fun i => (g i).val) := fun _ _ hi => g.map_rel_iff.mpr hi
  exact ⟨Set.range fun i => (g i).val, by rintro _ ⟨i, rfl⟩; exact (g i).2,
    (hg.orderIso _).ordinalType_congr.symm.trans (type_toType _)⟩

/-- `s` is homogeneous of colour `i` for the pair colouring `c`. -/
def Homogeneous {V C : Type*} (c : Sym2 V → C) (i : C) (s : Set V) : Prop :=
  s.Pairwise fun x y => c s(x, y) = i

theorem Homogeneous.subset {V C : Type*} {c : Sym2 V → C} {i : C} {s t : Set V}
    (h : Homogeneous c i s) (hts : t ⊆ s) : Homogeneous c i t :=
  Set.Pairwise.mono hts h

/-- The balanced relation `α → (β)²_C`. -/
def Arrow (α β : Ordinal.{u}) (C : Type*) : Prop :=
  ∀ c : Sym2 α.ToType → C, ∃ i s, Homogeneous c i s ∧ typeLT s = β

/-- Target monotonicity. -/
theorem Arrow.target_mono {α β β' : Ordinal.{u}} {C : Type*} (h : Arrow α β' C) (hβ : β ≤ β') :
    Arrow α β C := by
  intro c
  obtain ⟨i, s, hs, rfl⟩ := h c
  obtain ⟨t, hts, ht⟩ := exists_subset_type_eq hβ
  exact ⟨i, t, hs.subset hts, ht⟩

/-- Source monotonicity, by restriction along an order embedding. -/
theorem Arrow.source_mono {α α' β : Ordinal.{u}} {C : Type*} (h : Arrow α β C) (hα : α ≤ α') :
    Arrow α' β C := by
  intro c
  obtain ⟨g⟩ := type_le_iff'.mp ((type_toType α).le.trans (hα.trans (type_toType α').ge))
  have hg : StrictMono g := fun _ _ hi => g.map_rel_iff.mpr hi
  obtain ⟨i, s, hs, ht⟩ := h fun p => c (p.map g)
  refine ⟨i, g '' s, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact hs hx hy fun e => hne (congrArg g e)
  · exact (hg.strictMonoOn s).orderIso _ _ |>.ordinalType_congr.symm.trans ht

/-- Colour reduction along an injective palette map; the target needs two points so that the
homogeneous colour is actually attained. -/
theorem Arrow.palette_mono {α β : Ordinal.{u}} {C C' : Type*} (h : Arrow α β C') (e : C ↪ C')
    (hβ : 2 ≤ β) : Arrow α β C := by
  intro c
  obtain ⟨i, s, hs, ht⟩ := h fun p => e (c p)
  have hn : Nontrivial s := by
    rw [← one_lt_iff_nontrivial, ← card_type (· < · : s → s → Prop), ht]
    have := Ordinal.card_le_card hβ
    exact lt_of_lt_of_le (by simp) this
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := hn
  refine ⟨c s(x, y), s, fun a ha b hb hab => e.injective ?_, ht⟩
  exact (hs ha hb hab).trans (hs hx hy fun h => hxy (Subtype.ext h)).symm

/-- From a balanced two-colour relation to the unbalanced graph form used upstream. -/
theorem Arrow.ordinalRamsey {α δ β γ : Ordinal.{u}} (h : Arrow α δ (ULift.{u} Bool))
    (hβ : β ≤ δ) (hγ : γ ≤ δ) : OrdinalRamsey α β γ := by
  classical
  intro R B hc
  obtain ⟨i, s, hs, rfl⟩ := h (Sym2.lift ⟨fun x y => ⟨decide (R.Adj x y)⟩, fun x y => by
    simp [SimpleGraph.adj_comm]⟩)
  rcases i with ⟨_ | _⟩
  · obtain ⟨t, hts, ht⟩ := exists_subset_type_eq hγ
    refine Or.inr ⟨t, fun x hx y hy hne => ?_, ht⟩
    have hR : ¬ R.Adj x y := by simpa using hs (hts hx) (hts hy) hne
    have : (R ⊔ B).Adj x y := by simpa [hc.sup_eq_top] using hne
    exact this.resolve_left hR
  · obtain ⟨t, hts, ht⟩ := exists_subset_type_eq hβ
    exact Or.inl ⟨t, fun x hx y hy hne => by simpa using hs (hts hx) (hts hy) hne, ht⟩

/-! ### Combinatorial core -/

/-- Below each `y`, a colour class either contains a homogeneous set of type `κ⁺ + 1`, or has a
family of at most `κ` predecessors of `y` which no smaller `x` with `c s(x,y) = b` can extend. -/
theorem exists_blocking_family {V C U : Type u} [LinearOrder V] [WellFoundedLT V]
    {κ : Cardinal.{u}} (hU : #U = κ) (c : Sym2 V → C) (b : C)
    (hn : ¬ ∃ s, Homogeneous c b s ∧ typeLT s = (Order.succ κ).ord + 1) (y : V) :
    ∃ s : Set U, ∃ f : s → V, (∀ i, f i < y ∧ c s(f i, y) = b) ∧
      ∀ x < y, c s(x, y) = b → ¬ ∀ i, f i ≠ x ∧ c s(f i, x) = b := by
  let r := fun x z => x ≤ y ∧ z ≤ y ∧ c s(x, z) = b
  obtain ⟨M, hm, hy⟩ := (IsChain.singleton (r := r) (a := y)).exists_maxChain
  let Y : M := ⟨y, hy rfl⟩
  have pair : Homogeneous c b M := fun _ a _ z n =>
    (hm.1 a z n).elim (·.2.2) (fun h => (congrArg c Sym2.eq_swap).trans h.2.2)
  have small : typeLT M ≤ (Order.succ κ).ord := by
    by_contra! h
    obtain ⟨t, hts, ht⟩ := exists_subset_type_eq (Order.succ_le_of_lt h)
    exact hn ⟨t, pair.subset hts, ht⟩
  have hI : #(Set.Iio Y) ≤ #U := by
    rw [hU, ← card_type LT.lt, type_Iio_lt]
    refine Order.lt_succ_iff.mp ?_
    rw [← lt_ord]
    exact (typein_lt_type _ Y).trans_le small
  let E := Equiv.ofInjective _ (Classical.choice hI).injective
  refine ⟨_, fun i => (E.symm i).1.1, fun i => ⟨(E.symm i).2,
    pair (E.symm i).1.2 Y.2 (ne_of_lt (E.symm i).2)⟩, ?_⟩
  intro x hx hxy h
  have all (z : V) (hz : z ∈ M) : z ≠ x ∧ r z x := by
    by_cases ne : z = y
    · subst z; exact ⟨hx.ne', le_rfl, hx.le, (congrArg c Sym2.eq_swap).trans hxy⟩
    have l : z ≤ y := (hm.1 hz Y.2 ne).elim (·.1) (·.2.1)
    have := h (E ⟨⟨z, hz⟩, l.lt_of_ne ne⟩)
    simp only [Equiv.symm_apply_apply] at this
    exact ⟨this.1, l, hx.le, this.2⟩
  have eq := hm.2 (hm.1.insert fun z hz _ => Or.inr (all z hz).2) (Set.subset_insert x M)
  exact (all x (by rw [eq]; exact Set.mem_insert x M)).1 rfl

/-- There are at most `2 ^ κ` well-founded trees with node labels `C → Set U` and at most `κ`
children at each node. -/
theorem mk_codes_le {C U : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hC : #C ≤ κ)
    (hU : #U = κ) : #(WType fun s : C → Set U => Σ b, s b) ≤ 2 ^ κ := by
  have hc1 : ℵ₀ ≤ (2 : Cardinal.{u}) ^ κ := hκ.trans (cantor _).le
  have hD (s : C → Set U) : #(Σ b, s b) ≤ κ := by
    have : #(Σ b, s b) ≤ #(C × U) :=
      mk_le_of_injective (f := fun p => (p.1, (p.2 : U))) (by
        rintro ⟨b, x, hx⟩ ⟨b', x', hx'⟩ h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rfl)
    refine this.trans ?_
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, hU]
    exact mul_le_of_le hκ hC le_rfl
  refine WType.cardinalMk_le_of_le ((sum_le_mk_mul_iSup _).trans ?_)
  have p (s : C → Set U) : ((2 : Cardinal.{u}) ^ κ) ^ #(Σ b, s b) ≤ 2 ^ κ :=
    (power_le_power_left (aleph0_pos.trans_le hc1).ne' (hD s)).trans_eq
      (by rw [← power_mul, mul_eq_self hκ])
  have q : #(C → Set U) ≤ 2 ^ κ := by
    rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_set, hU, ← power_mul]
    exact power_le_power_left two_ne_zero (mul_le_of_le hκ le_rfl hC)
  exact (mul_le_mul' q (ciSup_le' p)).trans_eq (mul_eq_self hc1)

/-- **Erdős–Rado for pairs**, on an arbitrary well-order of size greater than `2 ^ κ`. -/
theorem erdos_rado_wellOrder {V C : Type u} [LinearOrder V] [WellFoundedLT V] {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hC : #C ≤ κ) (hV : 2 ^ κ < #V) (c : Sym2 V → C) :
    ∃ b s, Homogeneous c b s ∧ typeLT s = (Order.succ κ).ord + 1 := by
  by_contra! hn
  obtain ⟨U, hU⟩ : ∃ U : Type u, #U = κ := ⟨κ.out, mk_out κ⟩
  have : Nonempty V := mk_ne_zero_iff.mp (bot_le.trans_lt hV).ne'
  let := WellFoundedLT.toOrderBot V
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot V
  let D (s : C → Set U) := Σ b, s b
  let read := WType.elim (β := D) V fun p =>
    sInf {z | ∀ i, p.2 i ≠ z ∧ c s(p.2 i, z) = i.1}
  suffices Function.Surjective read from
    ((mk_le_of_surjective this).trans (mk_codes_le hκ hC hU)).not_gt hV
  intro y
  induction y using WellFoundedLT.induction with | ind y ih
  choose s f hf using fun b => exists_blocking_family hU c b
    (fun ⟨s, hs, ht⟩ => hn b s hs ht) y
  choose w hw using fun i : D s => ih (f i.1 i.2) ((hf i.1).1 i.2).1
  refine ⟨WType.mk s w, IsLeast.csInf_eq ?_⟩
  unfold read at hw
  simp only [hw]
  exact ⟨fun i => ⟨((hf i.1).1 i.2).1.ne, ((hf i.1).1 i.2).2⟩, fun x h =>
    le_of_not_gt fun hx => (hf (c s(x, y))).2 x hx rfl fun i => h ⟨_, i⟩⟩

/-- **Erdős–Rado theorem for pairs** (ZFC): `(2^κ)⁺ → (κ⁺ + 1)²_κ` for every infinite `κ`. -/
theorem erdos_rado {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) {C : Type u} (hC : #C ≤ κ) :
    Arrow (Order.succ ((2 : Cardinal.{u}) ^ κ)).ord ((Order.succ κ).ord + 1) C :=
  erdos_rado_wellOrder hκ hC (by rw [mk_ord_toType]; exact Order.lt_succ _)

/-! ### GCH substitution -/

/-- Transfer of upstream's universe-`0` GCH to `Cardinal.{u}` at finite alephs. -/
theorem two_power_aleph_nat (h : GCH) (n : ℕ) :
    (2 : Cardinal.{u}) ^ ℵ_ (n : Ordinal.{u}) = ℵ_ ((n + 1 : ℕ) : Ordinal.{u}) := by
  simpa using congrArg Cardinal.lift.{u} (h n)

/-- Under GCH, `ω_{n+2} → (ω_{n+1} + 1)²_{ℵ_n}` for every natural number `n`. -/
theorem erdos_rado_gch (h : GCH) (n : ℕ) {C : Type u} (hC : #C ≤ ℵ_ (n : Ordinal.{u})) :
    Arrow (ω_ ((n + 2 : ℕ) : Ordinal.{u})) (ω_ ((n + 1 : ℕ) : Ordinal.{u}) + 1) C := by
  have := erdos_rado (aleph0_le_aleph _) hC
  rw [two_power_aleph_nat h, succ_aleph, succ_aleph, ord_aleph, ord_aleph] at this
  exact_mod_cast this

theorem mk_ulift_bool_le (n : ℕ) : #(ULift.{u} Bool) ≤ ℵ_ (n : Ordinal.{u}) :=
  mk_le_aleph0.trans (aleph0_le_aleph _)

/-- Under GCH, `ω₃ → (ω₂ + 1, ω₂ + 1)²`. -/
theorem omega_three_ramsey (h : GCH) :
    OrdinalRamsey.{u} (ω_ 3) (ω_ 2 + 1) (ω_ 2 + 1) := by
  have := (erdos_rado_gch.{u} h 1 (mk_ulift_bool_le 1)).ordinalRamsey le_rfl le_rfl
  exact_mod_cast this

end OrdinalPartition

/-! ### The upstream statements -/

namespace Erdos1172

open OrdinalPartition

/-- **Erdős Problem 1172, Part 1**, exactly as stated upstream. -/
theorem erdos_1172.part1 :
    GCH → OrdinalRamsey (ω_ 3) (ω_ 2) (ω_ 1 + 2) := by
  intro h
  have hA := erdos_rado_gch h 1 (mk_ulift_bool_le 1)
  norm_num at hA
  refine hA.ordinalRamsey (Order.le_succ _) ?_
  exact ((isSuccLimit_omega 2).add_natCast_lt (omega_lt_omega.mpr one_lt_two) 2).le.trans
    (Order.le_succ _)

/-- The companion instance `ω₂ → (ω₁ + 1, ω₁ + 1)²`, exactly as stated upstream. -/
theorem erdos_rado_binary_instance (hGCH : GCH) :
    OrdinalRamsey (ω_ 2) (ω_ 1 + 1) (ω_ 1 + 1) := by
  have := (erdos_rado_gch hGCH 0 (mk_ulift_bool_le 0)).ordinalRamsey le_rfl le_rfl
  simpa using this

end Erdos1172

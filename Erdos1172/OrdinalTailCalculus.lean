import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-! # Ordinal-tail extraction calculus (Erdős #1172, lateral thread)

`tp S` is the order type of `S` inside a fixed well-ordered type; a colour class is a
`SimpleGraph`, the other colour is its complement. -/

open Cardinal Ordinal Set

universe u
namespace TailCalculus
variable {X : Type u} [LinearOrder X] [WellFoundedLT X]

/-- order type of a subset -/
noncomputable abbrev tp (S : Set X) : Ordinal.{u} := typeLT S

/-- common earlier neighbourhood of `T` inside `A` -/
def pre (G : SimpleGraph X) (A T : Set X) : Set X := {x ∈ A | ∀ t ∈ T, x < t ∧ G.Adj x t}

theorem tp_mono {S T : Set X} (h : S ⊆ T) : tp S ≤ tp T := type_mono h

omit [WellFoundedLT X] in
theorem pre_union (G : SimpleGraph X) (A T U : Set X) :
    pre G A (T ∪ U) = pre G (pre G A T) U := by
  ext x; simp only [pre, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨h, k⟩; exact ⟨⟨h, fun t ht => k t (Or.inl ht)⟩, fun t ht => k t (Or.inr ht)⟩
  · rintro ⟨⟨h, k⟩, l⟩; exact ⟨h, fun t ht => ht.elim (k t) (l t)⟩

/-- Type of an ordered union. -/
theorem tp_union {S T : Set X} (h : ∀ x ∈ S, ∀ y ∈ T, x < y) : tp (S ∪ T) = tp S + tp T := by
  have hd : Disjoint S T := by
    rw [Set.disjoint_left]; intro x hx hy; exact lt_irrefl _ (h x hx x hy)
  classical
  rw [tp, tp, tp, ← type_sum_lex, type_eq]
  refine ⟨⟨Equiv.Set.union hd, ?_⟩⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · rw [Equiv.Set.union_apply_left hd (a := ⟨x, Or.inl hx⟩) hx,
      Equiv.Set.union_apply_left hd (a := ⟨y, Or.inl hy⟩) hy]; simp; exact Iff.rfl
  · rw [Equiv.Set.union_apply_left hd (a := ⟨x, Or.inl hx⟩) hx,
      Equiv.Set.union_apply_right hd (a := ⟨y, Or.inr hy⟩) hy]; simp; exact h x hx y hy
  · rw [Equiv.Set.union_apply_right hd (a := ⟨x, Or.inr hx⟩) hx,
      Equiv.Set.union_apply_left hd (a := ⟨y, Or.inl hy⟩) hy]; simp; exact (h y hy x hx).le
  · rw [Equiv.Set.union_apply_right hd (a := ⟨x, Or.inr hx⟩) hx,
      Equiv.Set.union_apply_right hd (a := ⟨y, Or.inr hy⟩) hy]; simp; exact Iff.rfl

/-- Canonical splitting at an ordinal. -/
theorem tp_split (S : Set X) {a : Ordinal.{u}} (ha : a ≤ tp S) :
    ∃ S₁ S₂ : Set X, S₁ ∪ S₂ = S ∧ (∀ x ∈ S₁, ∀ y ∈ S₂, x < y) ∧ tp S₁ = a ∧
      a + tp S₂ = tp S := by
  suffices H : ∃ S₁ S₂ : Set X, S₁ ∪ S₂ = S ∧ (∀ x ∈ S₁, ∀ y ∈ S₂, x < y) ∧ tp S₁ = a by
    obtain ⟨S₁, S₂, h, hl, h1⟩ := H
    refine ⟨S₁, S₂, h, hl, h1, ?_⟩
    rw [← h1, ← tp_union hl, h]
  rcases ha.eq_or_lt with rfl | hlt
  · exact ⟨S, ∅, by simp, by simp, rfl⟩
  · obtain ⟨x, hx⟩ := typein_surj (α := S) (· < ·) hlt
    refine ⟨{s ∈ S | s < x.1}, {s ∈ S | x.1 ≤ s}, ?_, ?_, ?_⟩
    · ext s; simp only [mem_union, mem_ofPred_eq]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h; rcases lt_or_ge s x.1 with k | k
        · exact Or.inl ⟨h, k⟩
        · exact Or.inr ⟨h, k⟩
    · rintro s ⟨_, h⟩ t ⟨_, k⟩; exact h.trans_le k
    · rw [← hx, ← type_subrel, tp, type_eq]
      refine ⟨⟨⟨fun s => ⟨⟨s.1, s.2.1⟩, s.2.2⟩, fun s => ⟨s.1.1, s.1.2, s.2⟩,
        fun _ => rfl, fun _ => rfl⟩, ?_⟩⟩
      intro a b; rfl

theorem exists_subset_tp (S : Set X) {a : Ordinal.{u}} (ha : a ≤ tp S) :
    ∃ T ⊆ S, tp T = a := by
  obtain ⟨S₁, S₂, h, -, h1, -⟩ := tp_split S ha
  exact ⟨S₁, h ▸ subset_union_left, h1⟩

/-- **Exact tail extraction.** -/
theorem extraction (G : SimpleGraph X) (A : Set X) (a b : Ordinal.{u}) :
    (∃ S ⊆ A, G.IsClique S ∧ tp S = a + b) ↔
    ∃ T ⊆ A, G.IsClique T ∧ tp T = b ∧ ∃ H ⊆ pre G A T, G.IsClique H ∧ tp H = a := by
  constructor
  · rintro ⟨S, hS, hc, ht⟩
    obtain ⟨H, T, rfl, hl, h1, h2⟩ := tp_split S (a := a) (ht ▸ le_self_add)
    refine ⟨T, subset_union_right.trans hS, hc.subset subset_union_right, ?_, H, ?_,
      hc.subset subset_union_left, h1⟩
    · rw [ht] at h2; exact (add_right_inj a).1 h2
    · intro x hx
      exact ⟨hS (Or.inl hx), fun t ht => ⟨hl x hx t ht,
        hc (Or.inl hx) (Or.inr ht) (hl x hx t ht).ne⟩⟩
  · rintro ⟨T, hT, hTc, rfl, H, hH, hHc, rfl⟩
    refine ⟨H ∪ T, union_subset (fun x hx => (hH hx).1) hT, ?_,
      tp_union fun x hx t ht => ((hH hx).2 t ht).1⟩
    rintro x (hx | hx) y (hy | hy) hxy
    · exact hHc hx hy hxy
    · exact ((hH hx).2 y hy).2
    · exact ((hH hy).2 x hx).2.symm
    · exact hTc hx hy hxy

omit [WellFoundedLT X] in
/-- **Ordered block unions**, over any linear index (limits included): homogeneity of the
union is exactly blockwise homogeneity plus pairwise cross-compatibility. -/
theorem blocks_clique {ι : Type*} [LinearOrder ι] (G : SimpleGraph X) (B : ι → Set X)
    (hB : ∀ i, G.IsClique (B i)) (hc : ∀ i j, i < j → B i ⊆ pre G univ (B j)) :
    G.IsClique (⋃ i, B i) := by
  intro x hx y hy hxy
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  obtain ⟨j, hj⟩ := mem_iUnion.1 hy
  rcases lt_trichotomy i j with h | rfl | h
  · exact ((hc i j h hi).2 y hj).2
  · exact hB i hi hj hxy
  · exact ((hc j i h hj).2 x hi).2.symm

/-- The order type of an ordered block union is the lexicographic sum of the blocks. -/
theorem blocks_tp {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] (B : ι → Set X)
    (hc : ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x < y)
    [IsWellOrder (Σ i, B i) (Sigma.Lex (· < ·) fun _ => (· < ·))] :
    tp (⋃ i, B i) = type (Sigma.Lex (α := fun i => B i) (· < ·) fun _ => (· < ·)) := by
  symm
  rw [tp, type_eq]
  have key : ∀ p q : (Σ i, B i), Sigma.Lex (· < ·) (fun _ => (· < ·)) p q → p.2.1 < q.2.1 := by
    rintro _ _ (⟨x, y, h⟩ | ⟨x, y, h⟩)
    · exact hc _ _ h _ x.2 _ y.2
    · exact h
  let f : (Σ i, B i) → (⋃ i, B i : Set X) := fun p => ⟨p.2.1, mem_iUnion.2 ⟨p.1, p.2.2⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q h
      have h' : p.2.1 = q.2.1 := congrArg Subtype.val h
      rcases trichotomous_of (Sigma.Lex (α := fun i => B i) (· < ·) fun _ => (· < ·)) p q
        with k | k | k
      · exact absurd h' (key _ _ k).ne
      · exact k
      · exact absurd h' (key _ _ k).ne'
    · rintro ⟨x, hx⟩; obtain ⟨i, hi⟩ := mem_iUnion.1 hx; exact ⟨⟨i, x, hi⟩, rfl⟩
  refine ⟨⟨Equiv.ofBijective f hf, ?_⟩⟩
  intro p q
  refine ⟨fun h => ?_, fun h => key _ _ h⟩
  rcases trichotomous_of (Sigma.Lex (α := fun i => B i) (· < ·) fun _ => (· < ·)) p q
    with k | k | k
  · exact k
  · subst k; exact absurd h (lt_irrefl _)
  · exact absurd h (key _ _ k).asymm

/-- Block pigeonhole. -/
theorem two_block {g : Ordinal.{u}}
    (hg : ∀ S P Q : Set X, S ⊆ P ∪ Q → g ≤ tp S → g ≤ tp P ∨ g ≤ tp Q) :
    ∀ k m n : ℕ, m + n = k → ∀ S P Q : Set X, S ⊆ P ∪ Q → g * (k : ℕ) ≤ tp S →
      g * (m : ℕ) ≤ tp P ∨ g * (n : ℕ) ≤ tp Q := by
  intro k
  induction k with
  | zero => intro m n h S P Q _ _; left; obtain rfl : m = 0 := by omega
            simp
  | succ k ih =>
    intro m n hmn S P Q hS hk
    rcases m with _ | m
    · left; simp
    rcases n with _ | n
    · right; simp
    have hs : ∀ j : ℕ, g * ((j + 1 : ℕ) : Ordinal) = g + g * (j : ℕ) := by
      intro j; rw [add_comm j 1, Nat.cast_add, mul_add]; simp
    rw [hs] at hk
    obtain ⟨B, R, rfl, hl, hB, hR⟩ := tp_split S (le_self_add.trans hk)
    have hR' : g * (k : ℕ) ≤ tp R := by rw [← hR] at hk; exact (add_le_add_iff_left g).1 hk
    have step : ∀ U : Set X, g ≤ tp (U ∩ B) → ∀ j : ℕ, g * (j : ℕ) ≤ tp (U ∩ R) →
        g * ((j + 1 : ℕ) : Ordinal) ≤ tp U := by
      intro U h1 j h2
      rw [hs]
      calc g + g * (j : ℕ) ≤ tp (U ∩ B) + tp (U ∩ R) := add_le_add h1 h2
        _ = tp (U ∩ B ∪ U ∩ R) := (tp_union (S := U ∩ B) (T := U ∩ R)
            fun x hx y hy => hl x hx.2 y hy.2).symm
        _ ≤ tp U := tp_mono (union_subset inter_subset_left inter_subset_left)
    have hBs : B ⊆ (P ∩ B) ∪ (Q ∩ B) := fun x hx =>
      (hS (Or.inl hx)).imp (fun h => ⟨h, hx⟩) (fun h => ⟨h, hx⟩)
    have hRs : R ⊆ (P ∩ R) ∪ (Q ∩ R) := fun x hx =>
      (hS (Or.inr hx)).imp (fun h => ⟨h, hx⟩) (fun h => ⟨h, hx⟩)
    have mono : ∀ U : Set X, ∀ j : ℕ, g * (j : ℕ) ≤ tp (U ∩ R) → g * (j : ℕ) ≤ tp U :=
      fun U j h => h.trans (tp_mono inter_subset_left)
    rcases hg B _ _ hBs hB.ge with h | h
    · rcases ih m (n + 1) (by omega) R _ _ hRs hR' with h' | h'
      · exact Or.inl (step P h m h')
      · exact Or.inr (mono Q _ h')
    · rcases ih (m + 1) n (by omega) R _ _ hRs hR' with h' | h'
      · exact Or.inl (mono P _ h')
      · exact Or.inr (step Q h n h')

/-- **Indecomposable pigeonhole**: `ω ^ e → (ω ^ e)¹₂`. -/
theorem indecomposable (e : Ordinal.{u}) : ∀ S P Q : Set X, S ⊆ P ∪ Q → ω ^ e ≤ tp S →
    ω ^ e ≤ tp P ∨ ω ^ e ≤ tp Q := by
  induction e using Ordinal.limitRecOn with
  | zero =>
    intro S P Q hS h
    have key : ∀ U : Set X, ω ^ (0 : Ordinal.{u}) ≤ tp U ↔ U.Nonempty := by
      intro U
      rw [opow_zero, Order.one_le_iff_pos, pos_iff_ne_zero, type_ne_zero_iff_nonempty,
        nonempty_coe_sort]
    rw [key] at h
    rw [key, key]
    obtain ⟨x, hx⟩ := h
    exact (hS hx).imp (fun h => ⟨x, h⟩) (fun h => ⟨x, h⟩)
  | add_one d ih =>
    intro S P Q hS h
    by_contra hcon
    push Not at hcon
    obtain ⟨hP, hQ⟩ := hcon
    rw [opow_add_one] at h hP hQ
    obtain ⟨p, hp, hp'⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 hP
    obtain ⟨q, hq, hq'⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 hQ
    obtain ⟨p, rfl⟩ := lt_omega0.1 hp
    obtain ⟨q, rfl⟩ := lt_omega0.1 hq
    rcases two_block ih (p + q) p q rfl S P Q hS
      ((mul_le_mul_right (natCast_lt_omega0 _).le _).trans h) with k | k
    · exact absurd hp' k.not_gt
    · exact absurd hq' k.not_gt
  | limit l hl ih =>
    intro S P Q hS h
    by_contra hcon
    push Not at hcon
    obtain ⟨hP, hQ⟩ := hcon
    obtain ⟨p, hp, hp'⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero hl).1 hP
    obtain ⟨q, hq, hq'⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero hl).1 hQ
    rcases ih (max p q) (max_lt hp hq) S P Q hS
      ((opow_le_opow_right omega0_pos (max_lt hp hq).le).trans h) with k | k
    · exact absurd (hp'.trans_le (opow_le_opow_right omega0_pos (le_max_left _ _))) k.not_gt
    · exact absurd (hq'.trans_le (opow_le_opow_right omega0_pos (le_max_right _ _))) k.not_gt

/-! ## Pinned heads -/

/-- Points above `H` whose defect set in `H` has order type `< r`. -/
def good (G : SimpleGraph X) (H : Set X) (r : Ordinal.{u}) : Set X :=
  {t | (∀ h ∈ H, h < t) ∧ tp {h ∈ H | ¬ G.Adj h t} < r}

/-- A finite set of good points keeps a full-type common head (indecomposable type). -/
theorem pin_finite (G : SimpleGraph X) {e : Ordinal.{u}} {H : Set X} (hH : ω ^ e ≤ tp H)
    (F : Finset X) (hF : ↑F ⊆ good G H (ω ^ e)) : ω ^ e ≤ tp (pre G H F) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact hH.trans (tp_mono fun x hx => ⟨hx, by simp⟩)
  | insert t F _ ih =>
    have h1 := ih (fun x hx => hF (by simp [Finset.mem_coe.1 hx]))
    have ht := hF (show t ∈ (↑(insert t F) : Set X) by simp)
    refine (indecomposable e (pre G H F) (pre G H ↑(insert t F)) {h ∈ H | ¬ G.Adj h t} ?_
      h1).resolve_right ht.2.not_ge
    intro x hx
    by_cases hxt : G.Adj x t
    · refine Or.inl ⟨hx.1, fun s hs => ?_⟩
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hs) with rfl | hs
      · exact ⟨ht.1 x hx.1, hxt⟩
      · exact hx.2 s hs
    · exact Or.inr ⟨hx.1, hxt⟩

theorem card_lt_of_tp_lt {S : Set X} {k : Cardinal.{u}} (h : tp S < k.ord) : #S < k := by
  simpa using lt_ord.1 h

/-- Fewer than `k` good points keep a full common head (regular type `k`). -/
theorem pin_regular (G : SimpleGraph X) {k : Cardinal.{u}} (hk : k.IsRegular) {H T : Set X}
    (hH : k.ord ≤ tp H) (hT : T ⊆ good G H k.ord) (hTk : #T < k) :
    k.ord ≤ tp (pre G H T) := by
  by_contra hcon
  have h1 : #(pre G H T) < k := card_lt_of_tp_lt (not_le.1 hcon)
  have h2 : #(⋃ t ∈ T, {h ∈ H | ¬ G.Adj h t} : Set X) < k :=
    (card_biUnion_lt_iff_forall_of_isRegular hk hTk).2 fun t ht => card_lt_of_tp_lt (hT ht).2
  have h3 : H ⊆ pre G H T ∪ ⋃ t ∈ T, {h ∈ H | ¬ G.Adj h t} := by
    intro x hx
    by_cases hc : ∀ t ∈ T, G.Adj x t
    · exact Or.inl ⟨hx, fun t ht => ⟨(hT ht).1 x hx, hc t ht⟩⟩
    · push Not at hc
      obtain ⟨t, ht, hc⟩ := hc
      exact Or.inr (mem_biUnion ht ⟨hx, hc⟩)
  have h4 : #H < k := (mk_le_mk_of_subset h3).trans_lt
    ((mk_union_le _ _).trans_lt (add_lt_of_lt hk.aleph0_le h1 h2))
  have h5 : k ≤ #H := by simpa using ord_le.1 hH
  exact h4.not_ge h5

/-- A surviving full head and a homogeneous tail give the ordinal sum. -/
theorem glue (G : SimpleGraph X) {H T : Set X} {r : Ordinal.{u}} (hH : G.IsClique H)
    (hT : G.IsClique T) (h : r ≤ tp (pre G H T)) : ∃ S, G.IsClique S ∧ tp S = r + tp T := by
  obtain ⟨K, hK, hKt⟩ := exists_subset_tp _ h
  obtain ⟨S, -, hS, hSt⟩ := (extraction G univ r (tp T)).2 ⟨T, subset_univ _, hT, rfl, K,
    fun x hx => ⟨mem_univ _, (hK hx).2⟩, hH.subset fun x hx => (hK hx).1, hKt⟩
  exact ⟨S, hS, hSt⟩

theorem finite_of_tp_nat {T : Set X} {n : ℕ} (h : tp T = n) : T.Finite := by
  have : #T = n := by simpa using congrArg Ordinal.card h
  exact mk_set_lt_aleph0_iff.1 (this ▸ natCast_lt_aleph0)

/-- Forbidden finite tail in the good domain, for indecomposable head types. -/
theorem good_no_finite_tail (G : SimpleGraph X) {e : Ordinal.{u}} {n : ℕ}
    (hno : ¬ ∃ S, G.IsClique S ∧ tp S = ω ^ e + n) {H : Set X} (hH : G.IsClique H)
    (hHt : tp H = ω ^ e) : ¬ ∃ T ⊆ good G H (ω ^ e), G.IsClique T ∧ tp T = n := by
  rintro ⟨T, hT, hTc, hTn⟩
  have hf := finite_of_tp_nat hTn
  apply hno
  rw [← hTn]
  refine glue G hH hTc ?_
  have := pin_finite G hHt.ge hf.toFinset (by simpa using hT)
  simpa using this

/-- Forbidden short tail in the good domain, for regular head types. -/
theorem good_no_short_tail (G : SimpleGraph X) {k : Cardinal.{u}} (hk : k.IsRegular)
    {b : Ordinal.{u}} (hb : b < k.ord) (hno : ¬ ∃ S, G.IsClique S ∧ tp S = k.ord + b)
    {H : Set X} (hH : G.IsClique H) (hHt : tp H = k.ord) :
    ¬ ∃ T ⊆ good G H k.ord, G.IsClique T ∧ tp T = b := by
  rintro ⟨T, hT, hTc, rfl⟩
  exact hno (glue G hH hTc (pin_regular G hk hHt.ge hT (card_lt_of_tp_lt hb)))

/-- A set with no 2-element clique is a clique of the complement. -/
theorem compl_clique_of_no_pair (G : SimpleGraph X) {D : Set X}
    (h : ¬ ∃ T ⊆ D, G.IsClique T ∧ tp T = (2 : ℕ)) : Gᶜ.IsClique D := by
  intro x hx y hy hxy
  refine (SimpleGraph.compl_adj _ _ _).2 ⟨hxy, fun hadj => h ?_⟩
  wlog hlt : x < y generalizing x y
  · exact this hy hx hxy.symm hadj.symm (lt_of_le_of_ne (not_lt.1 hlt) hxy.symm)
  refine ⟨{x} ∪ {y}, ?_, ?_, ?_⟩
  · rintro z (rfl | rfl) <;> assumption
  · rintro a (rfl | rfl) b (rfl | rfl) hab
    · exact absurd rfl hab
    · exact hadj
    · exact hadj.symm
    · exact absurd rfl hab
  · rw [tp_union (by rintro a rfl b rfl; exact hlt)]
    simp [one_add_one_eq_two]

/-! ## Finitely-full families -/

theorem exists_strict_bound {k : Cardinal.{u}} (hk : k.IsRegular) (hX : typeLT X = k.ord)
    {S : Set X} (hS : #S < k) : ∃ t, ∀ s ∈ S, s < t := by
  by_contra hcon
  push Not at hcon
  have hc : #X = k := by simpa using congrArg Ordinal.card hX
  have h1 : #(⋃ s ∈ S, Iic s : Set X) < k :=
    (card_biUnion_lt_iff_forall_of_isRegular hk hS).2 fun s _ => by
      have := mk_Iic_lt s (by rw [hc, hX]) (hc ▸ hk.aleph0_le)
      rwa [hc] at this
  have h2 : (⋃ s ∈ S, Iic s : Set X) = Set.univ := by
    ext t; simpa using hcon t
  rw [h2, mk_univ, hc] at h1
  exact lt_irrefl _ h1

/-- **Zorn brick**: a head property which survives every sufficiently late cut survives all
finite cuts by members of one set of full size. -/
theorem exists_full_family {k : Cardinal.{u}} (hk : k.IsRegular) (hk0 : ℵ₀ < k)
    (hX : typeLT X = k.ord) (R : X → X → Prop) (K : Set X → Prop) (H₀ : Set X) (h₀ : K H₀)
    (step : ∀ H, K H → ∃ d, ∀ t, d ≤ t → K {h ∈ H | R h t}) :
    ∃ Z : Set X, #Z = k ∧ ∀ F : Finset X, ↑F ⊆ Z → K {h ∈ H₀ | ∀ t ∈ F, R h t} := by
  classical
  obtain ⟨Z, hZ⟩ := zorn_subset {Z : Set X | ∀ F : Finset X, ↑F ⊆ Z →
      K {h ∈ H₀ | ∀ t ∈ F, R h t}} (by
    intro c hc hch
    rcases c.eq_empty_or_nonempty with rfl | hne
    · refine ⟨∅, ?_, by simp⟩
      intro F hF
      obtain rfl : F = ∅ := by simpa using hF
      simpa using h₀
    · refine ⟨⋃₀ c, ?_, fun s hs => subset_sUnion_of_mem hs⟩
      intro F hF
      have : ∃ s ∈ c, (↑F : Set X) ⊆ s := by
        clear * - hF hch hne
        induction F using Finset.induction_on with
        | empty => obtain ⟨s, hs⟩ := hne; exact ⟨s, hs, by simp⟩
        | insert a F _ ih =>
          rw [Finset.coe_insert, insert_subset_iff] at hF
          obtain ⟨s, hs, hFs⟩ := ih hF.2
          obtain ⟨r, hr, har⟩ := hF.1
          rcases hch.total hs hr with h | h
          · exact ⟨r, hr, by rw [Finset.coe_insert, insert_subset_iff]; exact ⟨har, hFs.trans h⟩⟩
          · exact ⟨s, hs, by rw [Finset.coe_insert, insert_subset_iff]; exact ⟨h har, hFs⟩⟩
      obtain ⟨s, hs, hFs⟩ := this
      exact hc hs F hFs)
  have hc : #X = k := by simpa using congrArg Ordinal.card hX
  refine ⟨Z, le_antisymm (hc ▸ mk_set_le Z) ?_, hZ.prop⟩
  by_contra hlt
  rw [not_le] at hlt
  have hmem : ∀ F : Finset Z, (↑(F.map (Function.Embedding.subtype _)) : Set X) ⊆ Z := by
    intro F x hx; simp at hx; exact hx.1
  choose d hd using fun F : Finset Z => step _ (hZ.prop _ (hmem F))
  have hfin : #(Finset Z) < k := by
    rcases finite_or_infinite Z with h | h
    · exact (mk_lt_aleph0 (Finset Z)).trans hk0
    · rwa [mk_finset_of_infinite]
  obtain ⟨t, ht⟩ := exists_strict_bound hk hX (S := range d ∪ Z)
    ((mk_union_le _ _).trans_lt (add_lt_of_lt hk.aleph0_le (mk_range_le.trans_lt hfin) hlt))
  have htZ : t ∈ Z := by
    refine hZ.le_of_ge (y := insert t Z) ?_ (subset_insert _ _) (mem_insert _ _)
    intro F hF
    by_cases htF : t ∈ F
    · let F' : Finset Z := (F.erase t).subtype (· ∈ Z)
      have := hd F' t (ht _ (Or.inl (mem_range_self F'))).le
      convert this using 1
      ext x
      simp only [mem_ofPred_eq, Finset.mem_map, Function.Embedding.subtype_apply]
      constructor
      · rintro ⟨hx, h⟩
        refine ⟨⟨hx, ?_⟩, h t htF⟩
        rintro s ⟨a, ha, rfl⟩
        exact h _ (Finset.mem_of_mem_erase (by simpa [F'] using ha))
      · rintro ⟨⟨hx, h⟩, h'⟩
        refine ⟨hx, fun s hs => ?_⟩
        by_cases hst : s = t
        · exact hst ▸ h'
        · have hsZ : s ∈ Z := (hF hs).resolve_left hst
          exact h s ⟨⟨s, hsZ⟩, by simp [F', hst, hs], rfl⟩
    · exact hZ.prop F fun x hx => (hF hx).resolve_left fun h => htF (h ▸ hx)
  exact lt_irrefl _ (ht t (Or.inr htZ))

/-- **Finitely-full opposite families.** If good domains are always small, each homogeneous
head has a full-size set of points any finitely many of which share a full-type
opposite-colour common earlier neighbourhood in that head. -/
theorem full_family (G : SimpleGraph X) {k : Cardinal.{u}} (hk : k.IsRegular) (hk0 : ℵ₀ < k)
    (hX : typeLT X = k.ord) {r : Ordinal.{u}} (hr : r < k.ord)
    (hgood : ∀ H, G.IsClique H → tp H = r → tp (good G H r) < k.ord)
    {H₀ : Set X} (hc : G.IsClique H₀) (h₀ : tp H₀ = r) :
    ∃ Z : Set X, #Z = k ∧ ∀ F : Finset X, ↑F ⊆ Z → tp (pre Gᶜ H₀ F) = r := by
  obtain ⟨Z, hZ, h⟩ := exists_full_family hk hk0 hX (fun h t => h < t ∧ Gᶜ.Adj h t)
    (fun H => H ⊆ H₀ ∧ r ≤ tp H) H₀ ⟨subset_rfl, h₀.ge⟩ (by
      rintro H ⟨hH, hHr⟩
      obtain ⟨H', hH', ht'⟩ := exists_subset_tp H hHr
      obtain ⟨d, hd⟩ := exists_strict_bound hk hX (S := H' ∪ good G H' r)
        ((mk_union_le _ _).trans_lt (add_lt_of_lt hk.aleph0_le (card_lt_of_tp_lt (ht' ▸ hr))
          (card_lt_of_tp_lt (hgood H' (hc.subset (hH'.trans hH)) ht'))))
      refine ⟨d, fun t hdt => ⟨fun x hx => hH hx.1, ?_⟩⟩
      have hlt : ∀ x ∈ H', x < t := fun x hx => (hd x (Or.inl hx)).trans_le hdt
      by_contra hcon
      have : t ∈ good G H' r := by
        refine ⟨hlt, lt_of_le_of_lt (tp_mono ?_) (not_le.1 hcon)⟩
        rintro x ⟨hx, hn⟩
        exact ⟨hH' hx, hlt x hx, (SimpleGraph.compl_adj _ _ _).2 ⟨(hlt x hx).ne, hn⟩⟩
      exact absurd ((hd t (Or.inr this)).trans_le hdt) (lt_irrefl _))
  exact ⟨Z, hZ, fun F hF => le_antisymm (h₀ ▸ tp_mono fun x hx => hx.1) (h F hF).2⟩

/-! ## Regular Erdős–Dushnik–Miller, relative to a subset -/

theorem edm {k : Cardinal.{u}} (hk : k.IsRegular) (hX : typeLT X = k.ord) (G : SimpleGraph X)
    (D : Set X) (hD : k.ord ≤ tp D) :
    (∃ S ⊆ D, G.IsClique S ∧ tp S = ω) ∨ (∃ S ⊆ D, Gᶜ.IsClique S ∧ tp S = k.ord) := by
  classical
  have hDc : k ≤ #D := by simpa using ord_le.1 hD
  let nx : Set X → X → Set X := fun E t => {s ∈ E | t < s ∧ G.Adj t s}
  by_cases hA : ∀ E ⊆ D, k ≤ #E → ∃ t ∈ E, k ≤ #(nx E t)
  · left
    let St := {E : Set X // E ⊆ D ∧ k ≤ #E}
    choose f hf1 hf2 using fun E : St => hA E.1 E.2.1 E.2.2
    let nxt : St → St := fun E => ⟨nx E.1 (f E), fun x hx => E.2.1 hx.1, hf2 E⟩
    let q : ℕ → St := fun n => nxt^[n] ⟨D, subset_rfl, hDc⟩
    have hq : ∀ n, q (n + 1) = nxt (q n) := fun n => Function.iterate_succ_apply' _ _ _
    have hanti : ∀ m n, m ≤ n → (q n).1 ⊆ (q m).1 := by
      intro m n h
      induction n, h using Nat.le_induction with
      | base => exact subset_rfl
      | succ n _ ih => rw [hq]; exact fun x hx => ih hx.1
    let t : ℕ → X := fun n => f (q n)
    have ht : ∀ n, t n ∈ (q n).1 := fun n => hf1 (q n)
    have hlt : ∀ m n, m < n → t m < t n ∧ G.Adj (t m) (t n) := by
      intro m n h
      have := hanti (m + 1) n h (ht n)
      rw [hq] at this
      exact this.2
    have hinj : StrictMono t := fun m n h => (hlt m n h).1
    have hinf : ω ≤ tp (range t) := by
      rw [← ord_aleph0, ord_le]
      simpa using infinite_range_of_injective hinj.injective
    obtain ⟨S, hS, hSt⟩ := exists_subset_tp _ hinf
    refine ⟨S, ?_, ?_, hSt⟩
    · intro x hx; obtain ⟨n, rfl⟩ := hS hx; exact (q n).2.1 (ht n)
    · intro x hx y hy hxy
      obtain ⟨m, rfl⟩ := hS hx
      obtain ⟨n, rfl⟩ := hS hy
      rcases lt_trichotomy m n with h | rfl | h
      · exact (hlt m n h).2
      · exact absurd rfl hxy
      · exact (hlt n m h).2.symm
  · right
    push Not at hA
    obtain ⟨E, hED, hEc, hE⟩ := hA
    obtain ⟨S, hS⟩ := zorn_subset {S : Set X | S ⊆ E ∧ Gᶜ.IsClique S} (by
      intro c hc hch
      refine ⟨⋃₀ c, ⟨sUnion_subset fun s hs => (hc hs).1, ?_⟩, fun s => subset_sUnion_of_mem⟩
      rintro x ⟨s, hs, hx⟩ y ⟨r, hr, hy⟩ hxy
      rcases hch.total hs hr with h | h
      · exact (hc hr).2 (h hx) hy hxy
      · exact (hc hs).2 hx (h hy) hxy)
    have hSk : k ≤ #S := by
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨b, hb⟩ := exists_strict_bound hk hX hlt
      have hXc : #X = k := by simpa using congrArg Ordinal.card hX
      have h1 : #(⋃ s ∈ S, nx E s : Set X) < k :=
        (card_biUnion_lt_iff_forall_of_isRegular hk hlt).2 fun s hs => hE s (hS.prop.1 hs)
      have h2 : #(Iic b) < k := by
        have := mk_Iic_lt b (by rw [hXc, hX]) (hXc ▸ hk.aleph0_le)
        rwa [hXc] at this
      have h3 : ¬ E ⊆ Iic b ∪ ⋃ s ∈ S, nx E s := fun h => hEc.not_gt
        ((mk_le_mk_of_subset h).trans_lt
          ((mk_union_le _ _).trans_lt (add_lt_of_lt hk.aleph0_le h2 h1)))
      obtain ⟨t, htE, ht⟩ := not_subset.1 h3
      simp only [mem_union, not_or, mem_Iic, not_le, mem_iUnion, not_exists] at ht
      have hadj : ∀ s ∈ S, ¬ G.Adj s t := fun s hs h =>
        ht.2 s hs ⟨htE, (hb s hs).trans ht.1, h⟩
      have : t ∈ S := by
        refine hS.le_of_ge (y := insert t S) ⟨insert_subset htE hS.prop.1, ?_⟩
          (subset_insert _ _) (mem_insert _ _)
        rintro x (rfl | hx) y (rfl | hy) hxy
        · exact absurd rfl hxy
        · exact (SimpleGraph.compl_adj _ _ _).2 ⟨hxy, fun h => hadj y hy h.symm⟩
        · exact (SimpleGraph.compl_adj _ _ _).2 ⟨hxy, hadj x hx⟩
        · exact hS.prop.2 hx hy hxy
      exact lt_asymm (hb t this) ht.1
    have : k.ord ≤ tp S := by rw [ord_le]; simpa using hSk
    obtain ⟨S', hS', ht'⟩ := exists_subset_tp S this
    exact ⟨S', hS'.trans (hS.prop.1.trans hED), hS.prop.2.subset hS', ht'⟩

/-! ## Erdős #1172 instances

Caution: parts 1–3 are true under GCH (Erdős–Rado; tokengr1nder; D. Seijo), so under GCH the
hypotheses of the `*_countercolouring*` theorems below are contradictory and those theorems are
vacuous there. They are kept as worked examples of the calculus only. -/

/-- Verbatim copy of `OrdinalRamsey` from FormalConjecturesForMathlib. -/
def OrdinalRamsey (α β γ : Ordinal.{u}) : Prop :=
  ∀ red blue : SimpleGraph α.ToType, IsCompl red blue →
    (∃ s, red.IsClique s ∧ typeLT s = β) ∨
    (∃ s, blue.IsClique s ∧ typeLT s = γ)

/-- Transfer of a partition relation to a large subset of any well order. -/
theorem OrdinalRamsey.on_subset {a b c : Ordinal.{u}} (h : OrdinalRamsey a b c)
    (G : SimpleGraph X) {D : Set X} (hD : a ≤ tp D) :
    (∃ S ⊆ D, G.IsClique S ∧ tp S = b) ∨ (∃ S ⊆ D, Gᶜ.IsClique S ∧ tp S = c) := by
  obtain ⟨D', hD', ht⟩ := exists_subset_tp D hD
  rw [← type_toType a, tp, type_eq] at ht
  obtain ⟨e⟩ := ht
  let f : a.ToType → X := fun x => (e.symm x).1
  have hf : ∀ x y, f x < f y ↔ x < y := fun x y => e.symm.map_rel_iff
  have hinj : Function.Injective f := fun x y h => e.symm.injective (Subtype.ext h)
  have him : ∀ s : Set a.ToType, tp (f '' s) = tp s := by
    intro s
    symm
    rw [tp, tp, type_eq]
    refine ⟨⟨Equiv.Set.image f s hinj, ?_⟩⟩
    intro x y
    exact hf x.1 y.1
  have hsub : ∀ s : Set a.ToType, f '' s ⊆ D := by
    rintro s _ ⟨x, -, rfl⟩; exact hD' (e.symm x).2
  rcases h (G.comap f) (G.comap f)ᶜ isCompl_compl with ⟨s, hs, hst⟩ | ⟨s, hs, hst⟩
  · refine Or.inl ⟨f '' s, hsub s, ?_, (him s).trans hst⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact hs hx hy fun h => hxy (h ▸ rfl)
  · refine Or.inr ⟨f '' s, hsub s, ?_, (him s).trans hst⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have := hs hx hy fun h => hxy (h ▸ rfl)
    exact (SimpleGraph.compl_adj _ _ _).2 ⟨hxy, ((SimpleGraph.compl_adj _ _ _).1 this).2⟩

/-- The `+2` endpoint case, both ordinals arbitrary: head type indecomposable. -/
theorem full_family_two (G : SimpleGraph X) {k : Cardinal.{u}} (hk : k.IsRegular) (hk0 : ℵ₀ < k)
    (hX : typeLT X = k.ord) {e c : Ordinal.{u}} (he : ω ^ e < k.ord) (hc : c < k.ord)
    (h1 : ¬ ∃ S, G.IsClique S ∧ tp S = ω ^ e + 2) (h2 : ¬ ∃ S, Gᶜ.IsClique S ∧ tp S = c)
    {H : Set X} (hH : G.IsClique H) (hHt : tp H = ω ^ e) :
    ∃ Z : Set X, #Z = k ∧ ∀ F : Finset X, ↑F ⊆ Z → tp (pre Gᶜ H F) = ω ^ e := by
  refine full_family G hk hk0 hX he (fun H hH hHt => ?_) hH hHt
  have hD := compl_clique_of_no_pair G
    (good_no_finite_tail G (n := 2) (by simpa using h1) hH hHt)
  refine lt_of_lt_of_le (not_le.1 fun hle => ?_) hc.le
  obtain ⟨S, hS, hSt⟩ := exists_subset_tp _ hle
  exact h2 ⟨S, hD.subset hS, hSt⟩

theorem omega1_eq : ∃ e : Ordinal.{u}, ω_ 1 = ω ^ e := by
  rcases isPrincipal_add_iff_zero_or_omega0_opow.1 (isPrincipal_add_omega (1 : Ordinal.{u}))
    with h | ⟨e, he⟩
  · exact absurd h (omega_pos 1).ne'
  · exact ⟨e, he.symm⟩

theorem head3_eq : ∃ e : Ordinal.{u}, ω_ 1 ^ (ω + 2 : Ordinal.{u}) = ω ^ e := by
  obtain ⟨e, he⟩ := omega1_eq.{u}
  exact ⟨e * (ω + 2), by rw [he, opow_mul]⟩

theorem reg (n : Ordinal.{u}) : (ℵ_ (n + 1)).IsRegular := isRegular_aleph_add_one n

theorem head3_lt : ω_ 1 ^ (ω + 2 : Ordinal.{u}) < ω_ 2 := by
  have h12 : ω_ (1 : Ordinal.{u}) < ω_ 2 := omega_lt_omega.2 (by norm_num)
  have hp : IsPrincipal (· ^ ·) (ω_ (2 : Ordinal.{u})) := by
    rw [← ord_aleph]; exact isPrincipal_opow_ord (aleph0_le_aleph _)
  have h2 : (ω + 2 : Ordinal.{u}) < ω_ 2 := by
    have := isPrincipal_add_omega (2 : Ordinal.{u})
    have hw : ω < ω_ (2 : Ordinal.{u}) := (omega0_le_omega 1).trans_lt h12
    exact this hw ((natCast_lt_omega0 2).trans hw)
  exact hp h12 h2

theorem lt2 {a : Ordinal.{u}} (h : a < ω_ 2) : a + 2 < ω_ 2 :=
  isPrincipal_add_omega (2 : Ordinal.{u}) h
    ((natCast_lt_omega0 2).trans_le (omega0_le_omega 2))

/-- **Part 3, unconditional ZFC necessary condition on a countercolouring.**  If
`ω₂ → (ω₁^(ω+2)+2, ω₁+2)²` fails there is one colouring in which every red head of type
`ω₁^(ω+2)` and every blue head of type `ω₁` has an `ℵ₂`-sized family of later points, any
finitely many of which share a full-type opposite-colour neighbourhood in the head. -/
theorem part3_countercolouring
    (h : ¬ OrdinalRamsey (ω_ 2 : Ordinal.{u}) (ω_ 1 ^ (ω + 2 : Ordinal.{u}) + 2) (ω_ 1 + 2)) :
    ∃ red blue : SimpleGraph (ω_ 2 : Ordinal.{u}).ToType, IsCompl red blue ∧
      (¬ ∃ S, red.IsClique S ∧ tp S = ω_ 1 ^ (ω + 2 : Ordinal.{u}) + 2) ∧
      (¬ ∃ S, blue.IsClique S ∧ tp S = ω_ 1 + 2) ∧
      (∀ H : Set (ω_ 2 : Ordinal.{u}).ToType, red.IsClique H → tp H = ω_ 1 ^ (ω + 2 : Ordinal.{u}) →
        ∃ Z : Set (ω_ 2 : Ordinal.{u}).ToType, #Z = ℵ_ 2 ∧ ∀ F : Finset (ω_ 2 : Ordinal.{u}).ToType, (↑F : Set (ω_ 2 : Ordinal.{u}).ToType) ⊆ Z →
          tp (pre blue H (↑F : Set (ω_ 2 : Ordinal.{u}).ToType)) = ω_ 1 ^ (ω + 2 : Ordinal.{u})) ∧
      (∀ H : Set (ω_ 2 : Ordinal.{u}).ToType, blue.IsClique H → tp H = ω_ 1 →
        ∃ Z : Set (ω_ 2 : Ordinal.{u}).ToType, #Z = ℵ_ 2 ∧ ∀ F : Finset (ω_ 2 : Ordinal.{u}).ToType, (↑F : Set (ω_ 2 : Ordinal.{u}).ToType) ⊆ Z → tp (pre red H (↑F : Set (ω_ 2 : Ordinal.{u}).ToType)) = ω_ 1) := by
  unfold OrdinalRamsey at h
  push Not at h
  obtain ⟨red, blue, hc, hr, hb⟩ := h
  have hr' : ¬ ∃ S, red.IsClique S ∧ tp S = ω_ 1 ^ (ω + 2 : Ordinal.{u}) + 2 :=
    fun ⟨S, h, k⟩ => hr S h k
  have hb' : ¬ ∃ S, blue.IsClique S ∧ tp S = ω_ 1 + 2 := fun ⟨S, h, k⟩ => hb S h k
  obtain rfl : redᶜ = blue := hc.compl_eq
  have hreg : (ℵ_ (2 : Ordinal.{u})).IsRegular := by
    have := reg.{u} 1; rwa [one_add_one_eq_two] at this
  have h0 : ℵ₀ < ℵ_ (2 : Ordinal.{u}) := by
    rw [← aleph_zero]; exact aleph_lt_aleph.2 (by norm_num)
  have hX : typeLT (ω_ 2 : Ordinal.{u}).ToType = (ℵ_ (2 : Ordinal.{u})).ord := by simp
  have h12 : ω_ (1 : Ordinal.{u}) < ω_ 2 := omega_lt_omega.2 (by norm_num)
  refine ⟨red, redᶜ, hc, hr', hb', ?_, ?_⟩
  · intro H hH hHt
    obtain ⟨e, he⟩ := head3_eq.{u}
    rw [he] at hHt hr' ⊢
    exact full_family_two red hreg h0 hX (by rw [ord_aleph, ← he]; exact head3_lt)
      (by rw [ord_aleph]; exact lt2 h12) hr' hb' hH hHt
  · intro H hH hHt
    obtain ⟨e, he⟩ := omega1_eq.{u}
    have hlt : ω ^ e < (ℵ_ (2 : Ordinal.{u})).ord := by rw [ord_aleph, ← he]; exact h12
    rw [he] at hHt hb'
    have := full_family_two redᶜ hreg h0 hX hlt
      (by rw [ord_aleph]; exact lt2 head3_lt) hb' (by rwa [compl_compl]) hH hHt
    rw [compl_compl] at this
    rwa [he]

/-! ## Unbalanced Erdős–Rado by closing off (no stationary sets) -/

theorem mk_iUnion_le_of {ι Y : Type u} {m : Cardinal.{u}} (hm : ℵ₀ ≤ m) (f : ι → Set Y)
    (h1 : #ι ≤ m) (h2 : ∀ i, #(f i) ≤ m) : #(⋃ i, f i) ≤ m :=
  (mk_iUnion_le f).trans (mul_le_of_le hm h1 (ciSup_le' h2))

/-- Stages of the closure of `∅` under an operation on small sets. -/
inductive Cl {Y I : Type u} [LT I] (q : Cardinal.{u}) (op : Set Y → Set Y) : I → Y → Prop
  | mk (i j : I) (h : j < i) (C : Set Y) (hC : ∀ c ∈ C, Cl q op j c) (hq : #C ≤ q) (x : Y)
      (hx : x ∈ op C) : Cl q op i x

/-- A set of size `≤ m` closed under an operation on its subsets of size `≤ q`. -/
theorem exists_closed {Y : Type u} {q m : Cardinal.{u}} (hq : ℵ₀ ≤ q) (hqm : q < m)
    (hm : m ^ q ≤ m) (op : Set Y → Set Y) (hop : ∀ C, #(op C) ≤ m) :
    ∃ M : Set Y, #M ≤ m ∧ ∀ C ⊆ M, #C ≤ q → op C ⊆ M := by
  have hm0 : ℵ₀ ≤ m := hq.trans hqm.le
  have hreg : (Order.succ q).IsRegular := isRegular_succ hq
  let I := (Order.succ q).ord.ToType
  have hI : typeLT I = (Order.succ q).ord := type_toType _
  have hIc : #I ≤ m := by
    have : #I = Order.succ q := by simp [I]
    rw [this]; exact Order.succ_le_of_lt hqm
  let M : I → Set Y := fun i => {x | Cl q op i x}
  have hcard : ∀ i, #(M i) ≤ m := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hsub : M i ⊆ ⋃ j : Iio i, ⋃ C : {C : Set (M j.1) // #C ≤ q},
          op (Subtype.val '' C.1) := by
        rintro x ⟨_, j, hj, C, hC, hq', _, hx⟩
        refine mem_iUnion.2 ⟨⟨j, hj⟩, mem_iUnion.2 ⟨⟨Subtype.val ⁻¹' C, ?_⟩, ?_⟩⟩
        · exact (mk_preimage_of_injective _ _ Subtype.val_injective).trans hq'
        · have : Subtype.val '' (Subtype.val ⁻¹' C : Set (M j)) = C := by
            rw [Subtype.image_preimage_coe]; exact inter_eq_right.2 hC
          simpa only [this] using hx
      refine (mk_le_mk_of_subset hsub).trans
        (mk_iUnion_le_of hm0 _ ((mk_set_le _).trans hIc) fun j => ?_)
      refine mk_iUnion_le_of hm0 _ ?_ fun C => hop _
      exact (mk_bounded_set_le _ _).trans
        ((power_le_power_right (max_le (ih j.1 j.2) hm0)).trans hm)
  have hmono : ∀ i j, i ≤ j → M i ⊆ M j := by
    rintro i j hij x ⟨_, l, hl, C, hC, hq', _, hx⟩
    exact ⟨_, l, hl.trans_le hij, C, hC, hq', _, hx⟩
  refine ⟨⋃ i, M i, mk_iUnion_le_of hm0 _ hIc hcard, fun C hC hCq x hx => ?_⟩
  choose g hg using fun c : C => mem_iUnion.1 (hC c.2)
  obtain ⟨j, hj⟩ := exists_strict_bound hreg hI (S := range g)
    (mk_range_le.trans_lt (hCq.trans_lt (Order.lt_succ q)))
  obtain ⟨i, hi⟩ := exists_strict_bound hreg hI (S := {j})
    (by rw [mk_singleton]; exact one_lt_aleph0.trans_le hreg.aleph0_le)
  exact mem_iUnion.2 ⟨i, ⟨_, j, hi j rfl, C,
    fun c hc => hmono _ _ (hj _ ⟨⟨c, hc⟩, rfl⟩).le (hg ⟨c, hc⟩), hCq, _, hx⟩⟩

/-- **Unbalanced Erdős–Rado**: if `m ^ q ≤ m` then `m⁺ → (q⁺ + 1, m⁺)²`, relative to any
large subset. -/
theorem erdos_rado {q m : Cardinal.{u}} (hq : ℵ₀ ≤ q) (hqm : q < m) (hm : m ^ q ≤ m)
    (hX : typeLT X = (Order.succ m).ord) (G : SimpleGraph X) (D : Set X)
    (hD : (Order.succ m).ord ≤ tp D) :
    (∃ S ⊆ D, G.IsClique S ∧ tp S = (Order.succ q).ord + 1) ∨
    (∃ S ⊆ D, Gᶜ.IsClique S ∧ tp S = (Order.succ m).ord) := by
  classical
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hr, hb⟩ := hcon
  have hreg : (Order.succ m).IsRegular := isRegular_succ (hq.trans hqm.le)
  let Ext : Set X → Set X := fun C => {t ∈ D | ∀ c ∈ C, c < t ∧ G.Adj c t}
  have hB : ∀ C, ∃ B, Maximal (· ∈ {S : Set X | S ⊆ Ext C ∧ Gᶜ.IsClique S}) B := by
    intro C
    refine zorn_subset _ ?_
    intro c hc hch
    refine ⟨⋃₀ c, ⟨sUnion_subset fun s hs => (hc hs).1, ?_⟩, fun s => subset_sUnion_of_mem⟩
    rintro x ⟨s, hs, hx⟩ y ⟨r, hr, hy⟩ hxy
    rcases hch.total hs hr with h | h
    · exact (hc hr).2 (h hx) hy hxy
    · exact (hc hs).2 hx (h hy) hxy
  choose B hB using hB
  have hBc : ∀ C, #(B C) ≤ m := by
    intro C
    by_contra hlt
    have h1 : (Order.succ m).ord ≤ tp (B C) := by
      rw [ord_le]; simpa using not_le.1 hlt
    obtain ⟨S, hS, hSt⟩ := exists_subset_tp _ h1
    exact hb ⟨S, fun x hx => ((hB C).prop.1 (hS hx)).1, (hB C).prop.2.subset hS, hSt⟩
  obtain ⟨M, hMc, hM⟩ := exists_closed hq hqm hm B hBc
  obtain ⟨b, hbd⟩ := exists_strict_bound hreg hX (hMc.trans_lt (Order.lt_succ m))
  have hXc : #X = Order.succ m := by simpa using congrArg Ordinal.card hX
  have hDb : ¬ D ⊆ Iic b := by
    intro h
    have h1 := mk_Iic_lt b (by rw [hXc, hX]) (hXc ▸ hreg.aleph0_le)
    rw [hXc] at h1
    have h2 : Order.succ m ≤ #D := by simpa using ord_le.1 hD
    exact (h2.trans (mk_le_mk_of_subset h)).not_gt h1
  obtain ⟨t, htD, htb⟩ := not_subset.1 hDb
  have htM : ∀ x ∈ M, x < t := fun x hx => (hbd x hx).trans (not_le.1 htb)
  obtain ⟨C, hC⟩ := zorn_subset {C : Set X | C ⊆ M ∩ D ∧ G.IsClique C ∧
      ∀ c ∈ C, G.Adj c t} (by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨sUnion_subset fun s hs => (hc hs).1, ?_, ?_⟩,
      fun s => subset_sUnion_of_mem⟩
    · rintro x ⟨s, hs, hx⟩ y ⟨r, hr, hy⟩ hxy
      rcases hch.total hs hr with h | h
      · exact (hc hr).2.1 (h hx) hy hxy
      · exact (hc hs).2.1 hx (h hy) hxy
    · rintro x ⟨s, hs, hx⟩; exact (hc hs).2.2 x hx)
  obtain ⟨hCM, hCc, hCt⟩ := hC.prop
  by_cases hCq : #C ≤ q
  · have hBM : B C ⊆ M := hM C (fun x hx => (hCM hx).1) hCq
    have htE : t ∈ Ext C := ⟨htD, fun c hc => ⟨htM c (hCM hc).1, hCt c hc⟩⟩
    have : ∃ x ∈ B C, G.Adj x t := by
      by_contra hno
      push Not at hno
      have : t ∈ B C := by
        refine (hB C).le_of_ge (y := insert t (B C))
          ⟨insert_subset htE (hB C).prop.1, ?_⟩ (subset_insert _ _) (mem_insert _ _)
        rintro x (rfl | hx) y (rfl | hy) hxy
        · exact absurd rfl hxy
        · exact (SimpleGraph.compl_adj _ _ _).2 ⟨hxy, fun h => hno y hy h.symm⟩
        · exact (SimpleGraph.compl_adj _ _ _).2 ⟨hxy, hno x hx⟩
        · exact (hB C).prop.2 hx hy hxy
      exact lt_irrefl _ (htM t (hBM this))
    obtain ⟨x, hx, hxt⟩ := this
    have hxE : x ∈ Ext C := (hB C).prop.1 hx
    have : x ∈ C := by
      refine hC.le_of_ge (y := insert x C) ⟨insert_subset ⟨hBM hx, hxE.1⟩ hCM, ?_, ?_⟩
        (subset_insert _ _) (mem_insert _ _)
      · rintro a (rfl | ha) d (rfl | hd) hne
        · exact absurd rfl hne
        · exact (hxE.2 d hd).2.symm
        · exact (hxE.2 a ha).2
        · exact hCc ha hd hne
      · rintro a (rfl | ha)
        · exact hxt
        · exact hCt a ha
    exact lt_irrefl _ (hxE.2 x this).1
  · have h1 : (Order.succ q).ord ≤ tp C := by
      rw [ord_le]; simpa using not_le.1 hCq
    obtain ⟨S, hS, hSt⟩ := exists_subset_tp _ h1
    refine hr ⟨S ∪ {t}, union_subset (fun x hx => (hCM (hS hx)).2) (by simpa using htD), ?_, ?_⟩
    · rintro x (hx | rfl) y (hy | rfl) hxy
      · exact hCc (hS hx) (hS hy) hxy
      · exact hCt x (hS hx)
      · exact (hCt y (hS hy)).symm
      · exact absurd rfl hxy
    · rw [tp_union (by rintro x hx y rfl; exact htM x (hCM (hS hx)).1), hSt]
      simp

theorem succ_aleph (n m : ℕ) (h : n + 1 = m) :
    Order.succ (ℵ_ (n : Ordinal.{u})) = ℵ_ (m : Ordinal.{u}) := by
  subst h; push_cast; exact Cardinal.succ_aleph _

/-- the single cardinal-arithmetic instance of GCH used below -/
theorem pow_le {q : Cardinal.{u}} (h : (2 : Cardinal.{u}) ^ ℵ_ (1 : Ordinal.{u}) = ℵ_ 2)
    (hq : q ≤ ℵ_ 1) (hq0 : ℵ₀ ≤ q) : ℵ_ (2 : Ordinal.{u}) ^ q ≤ ℵ_ 2 := by
  rw [← h, ← power_mul, mul_eq_left (aleph0_le_aleph 1) hq
    (aleph0_pos.trans_le hq0).ne']

theorem ord_succ_aleph2 : (Order.succ (ℵ_ (2 : Ordinal.{u}))).ord = ω_ 3 := by
  have := succ_aleph.{u} 2 3 rfl
  push_cast at this
  rw [this, ord_aleph]

/-- `ω₃ → (ω₃, ω₂+1)²` from `2^ℵ₁ = ℵ₂`. -/
theorem er_omega3 (h : (2 : Cardinal.{u}) ^ ℵ_ (1 : Ordinal.{u}) = ℵ_ 2) :
    OrdinalRamsey (ω_ 3 : Ordinal.{u}) (ω_ 3) (ω_ 2 + 1) := by
  intro red blue hc
  obtain rfl : redᶜ = blue := hc.compl_eq
  have h12 : ℵ_ (1 : Ordinal.{u}) < ℵ_ 2 := aleph_lt_aleph.2 (by norm_num)
  have hs : Order.succ (ℵ_ (1 : Ordinal.{u})) = ℵ_ 2 := by
    have := succ_aleph.{u} 1 2 rfl; push_cast at this; exact this
  have key := erdos_rado (X := (ω_ 3 : Ordinal.{u}).ToType) (aleph0_le_aleph 1) h12
    (pow_le h le_rfl (aleph0_le_aleph 1)) (by rw [type_toType, ord_succ_aleph2]) redᶜ Set.univ
    (by rw [ord_succ_aleph2]
        have := type_eq.2 ⟨(OrderIso.Set.univ (α := (ω_ 3 : Ordinal.{u}).ToType)).toRelIsoLT⟩
        rw [tp, this, type_toType])
  rw [compl_compl, ord_succ_aleph2, hs, ord_aleph] at key
  rcases key with ⟨S, -, h1, h2⟩ | ⟨S, -, h1, h2⟩
  · exact Or.inr ⟨S, h1, h2⟩
  · exact Or.inl ⟨S, h1, h2⟩

theorem OrdinalRamsey.mono {a b c b' c' : Ordinal.{u}} (h : OrdinalRamsey a b c)
    (hb : b' ≤ b) (hc : c' ≤ c) : OrdinalRamsey a b' c' := by
  intro red blue hcp
  rcases h red blue hcp with ⟨S, h1, h2⟩ | ⟨S, h1, h2⟩
  · obtain ⟨T, hT, ht⟩ := exists_subset_tp S (hb.trans h2.ge)
    exact Or.inl ⟨T, h1.subset hT, ht⟩
  · obtain ⟨T, hT, ht⟩ := exists_subset_tp S (hc.trans h2.ge)
    exact Or.inr ⟨T, h1.subset hT, ht⟩

theorem om_lt {a b : ℕ} (h : a < b) : ω_ (a : Ordinal.{u}) < ω_ (b : Ordinal.{u}) :=
  omega_lt_omega.2 (by exact_mod_cast h)

/-- **Part 1 of #1172**, using only `2^ℵ₁ = ℵ₂` from GCH. -/
theorem part1 (h : (2 : Cardinal.{u}) ^ ℵ_ (1 : Ordinal.{u}) = ℵ_ 2) :
    OrdinalRamsey (ω_ 3 : Ordinal.{u}) (ω_ 2) (ω_ 1 + 2) := by
  have h12 : ω_ (1 : Ordinal.{u}) < ω_ 2 := omega_lt_omega.2 (by norm_num)
  have h23 : ω_ (2 : Ordinal.{u}) < ω_ 3 := by simpa using om_lt.{u} (a := 2) (b := 3) (by simp)
  exact (er_omega3 h).mono h23.le ((lt2 h12).le.trans le_self_add)

/-- The auxiliary relation of `part2_countercolouring`, from `2^ℵ₁ = ℵ₂`. -/
theorem aux_part2 (h : (2 : Cardinal.{u}) ^ ℵ_ (1 : Ordinal.{u}) = ℵ_ 2) :
    OrdinalRamsey (ω_ 3 : Ordinal.{u}) (ω_ 1) (ω_ 2 + ω) := by
  have h12 : ω_ (1 : Ordinal.{u}) < ω_ 2 := omega_lt_omega.2 (by norm_num)
  have h23 : ω_ (2 : Ordinal.{u}) < ω_ 3 := by simpa using om_lt.{u} (a := 2) (b := 3) (by simp)
  have h3 : ω_ (2 : Ordinal.{u}) + ω ≤ ω_ 3 :=
    (isPrincipal_add_omega (3 : Ordinal.{u}) h23
      ((omega0_le_omega 1).trans_lt (h12.trans h23))).le
  intro red blue hc
  rcases (er_omega3 h).mono h3 (h12.le.trans le_self_add) blue red hc.symm with k | k
  · exact Or.inr k
  · exact Or.inl k

/-- **Part 2.** The blue half is unconditional; the red half assumes the auxiliary relation
`ω₃ → (ω₁, ω₂+ω)²`, proved from `2^ℵ₁ = ℵ₂` in `aux_part2`. -/
theorem part2_countercolouring
    (h : ¬ OrdinalRamsey (ω_ 3 : Ordinal.{u}) (ω_ 2 + ω_ 1) (ω_ 2 + ω)) :
    ∃ red blue : SimpleGraph (ω_ 3 : Ordinal.{u}).ToType, IsCompl red blue ∧
      (¬ ∃ S, red.IsClique S ∧ tp S = ω_ 2 + ω_ 1) ∧
      (¬ ∃ S, blue.IsClique S ∧ tp S = ω_ 2 + ω) ∧
      (∀ H : Set (ω_ 3 : Ordinal.{u}).ToType, blue.IsClique H → tp H = ω_ 2 →
        ∃ Z : Set (ω_ 3 : Ordinal.{u}).ToType, #Z = ℵ_ 3 ∧ ∀ F : Finset (ω_ 3 : Ordinal.{u}).ToType, (↑F : Set (ω_ 3 : Ordinal.{u}).ToType) ⊆ Z → tp (pre red H (↑F : Set (ω_ 3 : Ordinal.{u}).ToType)) = ω_ 2) ∧
      (OrdinalRamsey (ω_ 3 : Ordinal.{u}) (ω_ 1) (ω_ 2 + ω) →
        ∀ H : Set (ω_ 3 : Ordinal.{u}).ToType, red.IsClique H → tp H = ω_ 2 →
        ∃ Z : Set (ω_ 3 : Ordinal.{u}).ToType, #Z = ℵ_ 3 ∧ ∀ F : Finset (ω_ 3 : Ordinal.{u}).ToType, (↑F : Set (ω_ 3 : Ordinal.{u}).ToType) ⊆ Z → tp (pre blue H (↑F : Set (ω_ 3 : Ordinal.{u}).ToType)) = ω_ 2) := by
  unfold OrdinalRamsey at h
  push Not at h
  obtain ⟨red, blue, hc, hr, hb⟩ := h
  have hr' : ¬ ∃ S, red.IsClique S ∧ tp S = ω_ 2 + ω_ 1 := fun ⟨S, h, k⟩ => hr S h k
  have hb' : ¬ ∃ S, blue.IsClique S ∧ tp S = ω_ 2 + ω := fun ⟨S, h, k⟩ => hb S h k
  obtain rfl : redᶜ = blue := hc.compl_eq
  have hreg2 : (ℵ_ (2 : Ordinal.{u})).IsRegular := by
    have := reg.{u} 1; rwa [one_add_one_eq_two] at this
  have hreg3 : (ℵ_ (3 : Ordinal.{u})).IsRegular := by
    have := reg.{u} 2; rwa [two_add_one_eq_three] at this
  have h0 : ℵ₀ < ℵ_ (3 : Ordinal.{u}) := by
    rw [← aleph_zero]; exact aleph_lt_aleph.2 (by norm_num)
  have hX : typeLT (ω_ 3 : Ordinal.{u}).ToType = (ℵ_ (3 : Ordinal.{u})).ord := by simp
  have h12 : ω_ (1 : Ordinal.{u}) < ω_ 2 := omega_lt_omega.2 (by norm_num)
  have h23 : ω_ (2 : Ordinal.{u}) < ω_ 3 := omega_lt_omega.2 (by
    exact_mod_cast (by norm_num : (2 : ℕ) < 3))
  have h2o : ω_ (2 : Ordinal.{u}) = (ℵ_ (2 : Ordinal.{u})).ord := (ord_aleph 2).symm
  refine ⟨red, redᶜ, hc, hr', hb', ?_, ?_⟩
  · intro H hH hHt
    have := full_family redᶜ hreg3 h0 hX (r := ω_ 2) (by rw [ord_aleph]; exact h23)
      (fun H hH hHt => ?_) hH hHt
    · rwa [compl_compl] at this
    · by_contra hcon
      rcases edm hreg3 hX redᶜ _ (not_lt.1 hcon) with ⟨S, hS, hSc, hSt⟩ | ⟨S, hS, hSc, hSt⟩
      · rw [h2o] at hS hHt hb'
        exact good_no_short_tail redᶜ hreg2 (b := ω)
          (by rw [ord_aleph]; exact (omega0_le_omega 1).trans_lt h12) hb' hH hHt
          ⟨S, hS, hSc, hSt⟩
      · rw [compl_compl] at hSc
        have hle : ω_ 2 + ω_ 1 ≤ tp S := by
          rw [hSt, ord_aleph]
          exact (isPrincipal_add_omega (3 : Ordinal.{u}) h23 (h12.trans h23)).le
        obtain ⟨S', hS', ht'⟩ := exists_subset_tp S hle
        exact hr' ⟨S', hSc.subset hS', ht'⟩
  · intro hE H hH hHt
    refine full_family red hreg3 h0 hX (r := ω_ 2) (by rw [ord_aleph]; exact h23)
      (fun H hH hHt => ?_) hH hHt
    by_contra hcon
    rw [not_lt, ord_aleph] at hcon
    rcases hE.on_subset red hcon with ⟨S, hS, hSc, hSt⟩ | ⟨S, -, hSc, hSt⟩
    · rw [h2o] at hS hHt hr'
      exact good_no_short_tail red hreg2 (b := ω_ 1) (by rw [ord_aleph]; exact h12) hr' hH hHt
        ⟨S, hS, hSc, hSt⟩
    · exact hb' ⟨S, hSc, hSt⟩

/-- **Part 2, under `2^ℵ₁ = ℵ₂` (an instance of GCH): both halves.** -/
theorem part2_countercolouring_GCH (hG : (2 : Cardinal.{u}) ^ ℵ_ (1 : Ordinal.{u}) = ℵ_ 2)
    (h : ¬ OrdinalRamsey (ω_ 3 : Ordinal.{u}) (ω_ 2 + ω_ 1) (ω_ 2 + ω)) :
    ∃ red blue : SimpleGraph (ω_ 3 : Ordinal.{u}).ToType, IsCompl red blue ∧
      (¬ ∃ S, red.IsClique S ∧ tp S = ω_ 2 + ω_ 1) ∧
      (¬ ∃ S, blue.IsClique S ∧ tp S = ω_ 2 + ω) ∧
      (∀ H : Set (ω_ 3 : Ordinal.{u}).ToType, blue.IsClique H → tp H = ω_ 2 →
        ∃ Z : Set (ω_ 3 : Ordinal.{u}).ToType, #Z = ℵ_ 3 ∧
          ∀ F : Finset (ω_ 3 : Ordinal.{u}).ToType, (↑F : Set (ω_ 3 : Ordinal.{u}).ToType) ⊆ Z →
            tp (pre red H (↑F : Set (ω_ 3 : Ordinal.{u}).ToType)) = ω_ 2) ∧
      (∀ H : Set (ω_ 3 : Ordinal.{u}).ToType, red.IsClique H → tp H = ω_ 2 →
        ∃ Z : Set (ω_ 3 : Ordinal.{u}).ToType, #Z = ℵ_ 3 ∧
          ∀ F : Finset (ω_ 3 : Ordinal.{u}).ToType, (↑F : Set (ω_ 3 : Ordinal.{u}).ToType) ⊆ Z →
            tp (pre blue H (↑F : Set (ω_ 3 : Ordinal.{u}).ToType)) = ω_ 2) := by
  obtain ⟨r, b, h1, h2, h3, h4, h5⟩ := part2_countercolouring h
  exact ⟨r, b, h1, h2, h3, h4, h5 (aux_part2 hG)⟩

/-- **Frontier form.** Under `2^ℵ₁ = ℵ₂`, for any colouring of `ω₃` without a `G`-homogeneous
`ω₂+τ` (`τ < ω₂`) and without a `Gᶜ`-homogeneous `σ` (`σ ≤ ω₃`), each `G`-head of type `ω₂` has
a finitely-full family of size `ℵ₃`. Covers `ω₃ → (ω₂+ω₁, ω₂+ω₁)²`, in both colours. -/
theorem full_family_omega3 (hG : (2 : Cardinal.{u}) ^ ℵ_ (1 : Ordinal.{u}) = ℵ_ 2)
    (G : SimpleGraph (ω_ 3 : Ordinal.{u}).ToType) {τ σ : Ordinal.{u}} (hτ : τ < ω_ 2)
    (hσ : σ ≤ ω_ 3) (h1 : ¬ ∃ S, G.IsClique S ∧ tp S = ω_ 2 + τ)
    (h2 : ¬ ∃ S, Gᶜ.IsClique S ∧ tp S = σ)
    {H : Set (ω_ 3 : Ordinal.{u}).ToType} (hH : G.IsClique H) (hHt : tp H = ω_ 2) :
    ∃ Z : Set (ω_ 3 : Ordinal.{u}).ToType, #Z = ℵ_ 3 ∧
      ∀ F : Finset (ω_ 3 : Ordinal.{u}).ToType, (↑F : Set (ω_ 3 : Ordinal.{u}).ToType) ⊆ Z →
        tp (pre Gᶜ H (↑F : Set (ω_ 3 : Ordinal.{u}).ToType)) = ω_ 2 := by
  have hreg2 : (ℵ_ (2 : Ordinal.{u})).IsRegular := by
    have := reg.{u} 1; rwa [one_add_one_eq_two] at this
  have hreg3 : (ℵ_ (3 : Ordinal.{u})).IsRegular := by
    have := reg.{u} 2; rwa [two_add_one_eq_three] at this
  have h0 : ℵ₀ < ℵ_ (3 : Ordinal.{u}) := by
    rw [← aleph_zero]; exact aleph_lt_aleph.2 (by norm_num)
  have hX : typeLT (ω_ 3 : Ordinal.{u}).ToType = (ℵ_ (3 : Ordinal.{u})).ord := by simp
  have h23 : ω_ (2 : Ordinal.{u}) < ω_ 3 := by simpa using om_lt.{u} (a := 2) (b := 3) (by simp)
  have h2o : ω_ (2 : Ordinal.{u}) = (ℵ_ (2 : Ordinal.{u})).ord := (ord_aleph 2).symm
  have hE : OrdinalRamsey (ω_ 3 : Ordinal.{u}) τ σ := by
    intro red blue hc
    rcases (er_omega3 hG).mono hσ (hτ.le.trans le_self_add) blue red hc.symm with k | k
    · exact Or.inr k
    · exact Or.inl k
  refine full_family G hreg3 h0 hX (r := ω_ 2) (by rw [ord_aleph]; exact h23)
    (fun H hH hHt => ?_) hH hHt
  by_contra hcon
  rw [not_lt, ord_aleph] at hcon
  rcases hE.on_subset G hcon with ⟨S, hS, hSc, hSt⟩ | ⟨S, -, hSc, hSt⟩
  · rw [h2o] at hS hHt h1
    exact good_no_short_tail G hreg2 (b := τ) (by rw [ord_aleph]; exact hτ) h1 hH hHt
      ⟨S, hS, hSc, hSt⟩
  · exact h2 ⟨S, hSc, hSt⟩

/-- `GCH` as defined in FormalConjecturesForMathlib. -/
def GCH : Prop := ∀ o : Ordinal.{0}, (2 : Cardinal.{0}) ^ ℵ_ o = ℵ_ (Order.succ o)

theorem GCH.at_one (h : GCH) : (2 : Cardinal.{0}) ^ ℵ_ (1 : Ordinal.{0}) = ℵ_ 2 := by
  rw [h 1, Order.succ_eq_add_one, one_add_one_eq_two]

/-- Part 1 from `GCH`, in universe 0 (already known: upstream PR #13084). -/
theorem erdos_1172_part1 :
    GCH → OrdinalRamsey (ω_ 3 : Ordinal.{0}) (ω_ 2) (ω_ 1 + 2) :=
  fun h => part1 h.at_one

/-! ## Failure of continuity at limits (fixed head domain, fixed tail) -/

/-- Every finite tail has an infinite common head, the whole tail has none. -/
theorem limit_failure : ∃ R : ℕ → ℕ → Prop,
    (∀ F : Finset ℕ, {n | ∀ m ∈ F, R n m}.Infinite) ∧ {n | ∀ m, R n m} = ∅ := by
  refine ⟨fun n m => m < n, fun F => ?_, ?_⟩
  · refine Set.infinite_of_forall_exists_gt fun a => ⟨max a (F.sup id) + 1, ?_, ?_⟩
    · intro m hm
      have : m ≤ F.sup id := Finset.le_sup (f := id) hm
      omega
    · omega
  · ext n; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
    exact ⟨n, lt_irrefl n⟩

end TailCalculus

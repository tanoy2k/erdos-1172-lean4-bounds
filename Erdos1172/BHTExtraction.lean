import Erdos1172.BHTStationary

/-! # Extraction of a red set from a good block (Erdős #1172, thread A, iteration 8)

A recursion of length `ω₁`: at each stage one child of an earlier node is added, immediately below
that node in the order of guides. The points obtained are pairwise red, and their order type is
computed by ordinal assembly (`assembly`). -/

open Cardinal Ordinal Set
universe u

namespace BHT
open TailCalculus OrdinalPartition ExtensionTheorem

theorem rec_choice {J : Type u} [LinearOrder J] [WellFoundedLT J] {α : Type u} [Nonempty α]
    (P : J → (J → α) → α → Prop)
    (hcongr : ∀ i f f' a, (∀ j < i, f j = f' j) → P i f a → P i f' a)
    (h : ∀ i f, ∃ a, P i f a) : ∃ f : J → α, ∀ i, P i f (f i) := by
  classical
  choose g hg using h
  let F : J → α := WellFounded.fix (wellFounded_lt (α := J)) fun i ih =>
    g i fun j => if h : j < i then ih j h else Classical.arbitrary α
  have hF : ∀ i, F i = g i fun j => if h : j < i then F j else Classical.arbitrary α := fun i =>
    WellFounded.fix_eq _ _ _
  refine ⟨F, fun i => ?_⟩
  have := hg i fun j => if h : j < i then F j else Classical.arbitrary α
  rw [← hF i] at this
  exact hcongr i _ F _ (fun j hj => by simp [hj]) this

section Assembly
variable {X I : Type u} [LinearOrder X] [WellFoundedLT X] [LinearOrder I] [WellFoundedLT I]

/-- **Ordinal assembly.** Increasing blocks such that beyond every index some bounded segment has
type at least `ρ` have a union of type at least `ρ * ω₁`. -/
theorem assembly (hIb : ∀ S : Set I, S.Countable → ∃ b, ∀ x ∈ S, x < b) (Z : I → Set X)
    (hZ : ∀ i j, i < j → ∀ x ∈ Z i, ∀ y ∈ Z j, x < y) {ρ : Ordinal.{u}}
    (h : ∀ i₀, ∃ i₁, ρ ≤ tp (⋃ i ∈ Ioc i₀ i₁, Z i)) : ρ * ω_ 1 ≤ tp (⋃ i, Z i) := by
  have hne : Nonempty I := ⟨(hIb ∅ countable_empty).choose⟩
  have key : ∀ δ : Ordinal.{u}, δ < ω_ 1 → ∃ i₁, ρ * δ ≤ tp (⋃ i ∈ Iic i₁, Z i) := by
    intro δ
    induction δ using Ordinal.limitRecOn with
    | zero =>
      intro _
      obtain ⟨b, -⟩ := hIb ∅ countable_empty
      exact ⟨b, by simp⟩
    | add_one δ ih =>
      intro hδ
      obtain ⟨i₀, h0⟩ := ih ((lt_add_one δ).trans hδ)
      obtain ⟨i₁, h1⟩ := h i₀
      refine ⟨max i₀ i₁, ?_⟩
      rw [mul_add_one]
      refine (add_le_add h0 h1).trans ?_
      rw [← tp_union]
      · refine tp_mono (union_subset ?_ ?_)
        · exact iUnion₂_subset fun i hi => subset_iUnion₂_of_subset i
            (le_trans hi (le_max_left _ _)) subset_rfl
        · exact iUnion₂_subset fun i hi => subset_iUnion₂_of_subset i
            (le_trans hi.2 (le_max_right _ _)) subset_rfl
      · intro x hx y hy
        obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 hx
        obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
        exact hZ i j (lt_of_le_of_lt hi hj.1) x hx y hy
    | limit δ hδl ih =>
      intro hδ
      choose! i hi using ih
      have hc : (Iio δ).Countable := by
        rw [← le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal]
        have : δ.card < ℵ_ 1 := by rwa [← lt_ord, ord_aleph]
        rw [← ExtensionTheorem.succ_aleph0, Order.lt_succ_iff] at this
        exact lift_le_aleph0.2 this
      obtain ⟨b, hb⟩ := hIb (i '' Iio δ) (hc.image i)
      refine ⟨b, (mul_le_iff_of_isSuccLimit hδl).2 fun δ' hδ' =>
        (hi δ' hδ' (hδ'.trans hδ)).trans (tp_mono ?_)⟩
      exact iUnion₂_subset fun j hj => subset_iUnion₂_of_subset j
        (le_trans hj (hb _ ⟨δ', hδ', rfl⟩).le) subset_rfl
  refine (mul_le_iff_of_isSuccLimit (isSuccLimit_omega 1)).2 fun δ hδ => ?_
  obtain ⟨i, hi⟩ := key δ hδ
  exact hi.trans (tp_mono (iUnion₂_subset fun j _ => subset_iUnion Z j))

end Assembly

section Extract
variable {X I : Type u} [LinearOrder X] (G : SimpleGraph X) (e : Req X I → X)

/-- Kinds of selectable children: `0` is the top rank `ω + 1`, `m + 1` is finite rank `≥ m`. -/
def Kc (f : I → ℕ) : ℕ → Blk X I → Prop
  | 0, b => Kf f univ b
  | m + 1, b => ∃ k ≥ m, Rk k b

def Ch (p b : Blk X I) : Prop := ∃ g A c, p = .node g A c ∧ ∃ k ∈ A, b = c k

variable [LinearOrder I] (f : I → ℕ) (τ : I → I × ℕ) (i₀ : I) (root : Blk X I)

def V (i : I) (N : I → Option (Blk X I)) (p : Blk X I) : Prop :=
  (τ i).1 < i ∧ N (τ i).1 = some p ∧ Good G e p ∧
    ∃ g A c, p = .node g A c ∧ ¬ {k | k ∈ A ∧ Kc f (τ i).2 (c k)}.Countable

def Step (i : I) (N : I → Option (Blk X I)) (a : Option (Blk X I)) : Prop :=
  (i = i₀ → a = some root) ∧
  (i ≠ i₀ → (∀ p, V G e f τ i N p → ∃ b, a = some b ∧ Ch p b ∧ Kc f (τ i).2 b ∧
    ∀ r < i, ∀ q, N r = some q → (Rel G e q (gd p) → Rel G e q (gd b)) ∧
      (Rel G e p (gd q) → Rel G e b (gd q))) ∧ ((¬ ∃ p, V G e f τ i N p) → a = none))

theorem exists_step (hIc : ∀ i : I, (Iio i).Countable) (i : I) (N : I → Option (Blk X I)) :
    ∃ a, Step G e f τ i₀ root i N a := by
  by_cases h0 : i = i₀
  · exact ⟨some root, fun _ => rfl, fun h => absurd h0 h⟩
  by_cases hV : ∃ p, V G e f τ i N p
  swap
  · exact ⟨none, fun h => absurd h h0, fun _ => ⟨fun p hp => absurd ⟨p, hp⟩ hV, fun _ => rfl⟩⟩
  obtain ⟨p, hp⟩ := hV
  obtain ⟨g, A, c, rfl, hA⟩ := hp.2.2.2
  have hg := hp.2.2.1
  let Bad : I → Set I := fun r => {k | k ∈ A ∧ ∃ q, N r = some q ∧
    ¬ ((Rel G e q g → Rel G e q (gd (c k))) ∧ (Rel G e (.node g A c) (gd q) → Rel G e (c k) (gd q)))}
  have hBad : ∀ r, (Bad r).Countable := fun r => by
    rcases hr : N r with _ | q
    · refine cm (I := I) countable_empty fun k hk => ?_
      obtain ⟨-, q, hq, -⟩ := hk
      rw [hr] at hq; cases hq
    · have h1 : {k | k ∈ A ∧ Rel G e q g ∧ ¬ Rel G e q (gd (c k))}.Countable := by
        by_cases h : Rel G e q g
        · exact cm (h.right G e hg) fun k hk => ⟨hk.1, hk.2.2⟩
        · exact cm (I := I) countable_empty fun k hk => h hk.2.1
      have h2 : {k | k ∈ A ∧ Rel G e (.node g A c) (gd q) ∧ ¬ Rel G e (c k) (gd q)}.Countable := by
        by_cases h : Rel G e (.node g A c) (gd q)
        · exact cm (h.left G e hg) fun k hk => ⟨hk.1, hk.2.2⟩
        · exact cm (I := I) countable_empty fun k hk => h hk.2.1
      refine cm (h1.union h2) fun k hk => ?_
      obtain ⟨hkA, q', hq, hk⟩ := hk
      rw [hr] at hq; cases hq
      by_contra hcon
      simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_not] at hcon
      exact hk ⟨hcon.1 hkA, hcon.2 hkA⟩
  obtain ⟨k, ⟨hkA, hkK⟩, hk⟩ : ∃ k ∈ {k | k ∈ A ∧ Kc f (τ i).2 (c k)}, k ∉ ⋃ r ∈ Iio i, Bad r := by
    by_contra! hcon
    exact hA (cm (I := I) ((hIc i).biUnion fun r _ => hBad r) hcon)
  refine ⟨some (c k), fun h => absurd h h0, fun _ => ⟨fun p' hp' => ?_, fun h => absurd ⟨_, hp⟩ h⟩⟩
  obtain rfl : p' = .node g A c := Option.some.inj (hp'.2.1.symm.trans hp.2.1)
  refine ⟨c k, rfl, ⟨g, A, c, rfl, k, hkA, rfl⟩, hkK, fun r hr q hq => ?_⟩
  by_contra hcon
  exact hk (mem_iUnion₂.2 ⟨r, hr, hkA, q, hq, hcon⟩)

theorem step_congr (i : I) (N N' : I → Option (Blk X I)) (a : Option (Blk X I))
    (h : ∀ j < i, N j = N' j) (hs : Step G e f τ i₀ root i N a) :
    Step G e f τ i₀ root i N' a := by
  have hV : ∀ p, V G e f τ i N' p ↔ V G e f τ i N p := fun p =>
    ⟨fun hp => ⟨hp.1, by rw [h _ hp.1]; exact hp.2.1, hp.2.2⟩,
      fun hp => ⟨hp.1, by rw [← h _ hp.1]; exact hp.2.1, hp.2.2⟩⟩
  refine ⟨hs.1, fun h0 => ⟨fun p hp => ?_, fun hn => (hs.2 h0).2 ?_⟩⟩
  · obtain ⟨b, h1, h2, h3, h4⟩ := (hs.2 h0).1 p ((hV p).1 hp)
    exact ⟨b, h1, h2, h3, fun r hr q hq => h4 r hr q (by rw [h r hr]; exact hq)⟩
  · simpa [hV] using hn

/-- `t` descends from `s`. -/
inductive Dsc (N : I → Option (Blk X I)) (s : I) : I → Prop
  | refl : Dsc N s s
  | step (t : I) (h0 : t ≠ i₀) (h : N t ≠ none) (hd : Dsc N s (τ t).1) : Dsc N s t

variable {G e f τ i₀ root} {N : I → Option (Blk X I)}
  (hN : ∀ i, Step G e f τ i₀ root i N (N i))
include hN

theorem parent {i : I} (h0 : i ≠ i₀) {b : Blk X I} (hb : N i = some b) :
    ∃ p, V G e f τ i N p ∧ Ch p b ∧ Kc f (τ i).2 b ∧ ∀ r < i, ∀ q, N r = some q →
      (Rel G e q (gd p) → Rel G e q (gd b)) ∧ (Rel G e p (gd q) → Rel G e b (gd q)) := by
  by_cases hV : ∃ p, V G e f τ i N p
  · obtain ⟨p, hp⟩ := hV
    obtain ⟨b', h1, h2⟩ := ((hN i).2 h0).1 p hp
    obtain rfl : b = b' := Option.some.inj (hb.symm.trans h1)
    exact ⟨p, hp, h2⟩
  · rw [((hN i).2 h0).2 hV] at hb; cases hb

theorem Ch.good {p b : Blk X I} (h : Ch p b) (hp : Good G e p) : Good G e b ∧ Rel G e b (gd p) := by
  clear hN
  obtain ⟨g, A, c, rfl, k, hk, rfl⟩ := h
  exact ⟨hp.1 k hk, hp.2.1 k hk⟩

theorem good_all (hroot : Good G e root) {i : I} {b : Blk X I} (hb : N i = some b) :
    Good G e b := by
  by_cases h0 : i = i₀
  · rw [(hN i).1 h0] at hb; cases hb; exact hroot
  · obtain ⟨p, hp, hc, -⟩ := parent hN h0 hb
    exact (hc.good hN hp.2.2.1).1

theorem total [WellFoundedLT I] (hi₀ : ∀ i, i₀ ≤ i) (i : I) : ∀ r < i, ∀ b q, N i = some b → N r = some q →
    Rel G e q (gd b) ∨ Rel G e b (gd q) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro r hr b q hb hq
    have h0 : i ≠ i₀ := fun h => (hi₀ r).not_gt (h ▸ hr)
    obtain ⟨p, hp, hc, -, hrule⟩ := parent hN h0 hb
    rcases lt_trichotomy r (τ i).1 with h | h | h
    · exact (ih _ hp.1 r h p q hp.2.1 hq).imp (hrule r hr q hq).1 (hrule r hr q hq).2
    · right
      obtain rfl : q = p := Option.some.inj (hq.symm.trans (h ▸ hp.2.1))
      exact (hc.good hN hp.2.2.1).2
    · exact (ih r hr _ h q p hq hp.2.1).symm.imp (hrule r hr q hq).1 (hrule r hr q hq).2

theorem below [WellFoundedLT I] (hi₀ : ∀ i, i₀ ≤ i) {i : I} (h0 : i ≠ i₀) {b p : Blk X I}
    (hb : N i = some b) (hp : N (τ i).1 = some p) {r : I} (hr : r < i) (hrj : r ≠ (τ i).1)
    {q : Blk X I} (hq : N r = some q) (h : gd q < gd p) : gd q < gd b := by
  obtain ⟨p', hp', hc, -, hrule⟩ := parent hN h0 hb
  obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp'.2.1)
  refine ((hrule r hr q hq).1 ?_).1
  rcases lt_or_gt_of_ne hrj with h' | h'
  · exact (total hN hi₀ _ r h' p q hp hq).resolve_right fun h2 => h2.1.not_gt h
  · exact (total hN hi₀ r _ h' q p hq hp).resolve_left fun h2 => h2.1.not_gt h

theorem Dsc.le {s t : I} (h : Dsc τ i₀ N s t) {p : Blk X I} (hp : N s = some p) :
    s ≤ t ∧ ∃ b, N t = some b ∧ gd b ≤ gd p := by
  induction h with
  | refl => exact ⟨le_rfl, p, hp, le_rfl⟩
  | step t h0 h hd ih =>
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨p', hp', hc, -⟩ := parent hN h0 hb
    obtain ⟨h1, b', hb', h2⟩ := ih
    obtain rfl : b' = p' := Option.some.inj (hb'.symm.trans hp'.2.1)
    exact ⟨h1.trans hp'.1.le, b, hb, (hc.good hN hp'.2.2.1).2.1.le.trans h2⟩

theorem Dsc.above [WellFoundedLT I] (hi₀ : ∀ i, i₀ ≤ i) {s t : I} (h : Dsc τ i₀ N s t)
    {p : Blk X I} (hp : N s = some p) {r : I} (hr : r < s) {q : Blk X I} (hq : N r = some q)
    (hqp : gd q < gd p) {b : Blk X I} (hb : N t = some b) : gd q < gd b := by
  induction h generalizing b with
  | refl => cases Option.some.inj (hp.symm.trans hb); exact hqp
  | step t h0 h hd ih =>
    obtain ⟨p', hp', -⟩ := parent hN h0 hb
    have h1 := (hd.le hN hp).1
    exact BHT.below hN hi₀ h0 hb hp'.2.1 (hr.trans_le (h1.trans hp'.1.le)) (hr.trans_le h1).ne hq
      (ih hp'.2.1)

omit hN in
variable (τ i₀ N) in
/-- Points obtained below stage `s`. -/
def Y (s : I) : Set X := {x | ∃ t, Dsc τ i₀ N s t ∧ N t = some (.pt x)}

theorem Y_clique [WellFoundedLT I] (hi₀ : ∀ i, i₀ ≤ i) (s : I) : G.IsClique (Y τ i₀ N s) := by
  have key : ∀ t t', t < t' → ∀ x y, N t = some (.pt x) → N t' = some (.pt y) → G.Adj x y := by
    intro t t' h x y hx hy
    rcases total hN hi₀ t' t h _ _ hy hx with h | h
    · exact (h.U G e).2
    · exact (h.U G e).2.symm
  rintro x ⟨t, -, ht⟩ y ⟨t', -, ht'⟩ hxy
  rcases lt_trichotomy t t' with h | rfl | h
  · exact key t t' h x y ht ht'
  · cases Option.some.inj (ht.symm.trans ht'); exact absurd rfl hxy
  · exact (key t' t h y x ht' ht).symm

omit hN in
variable (τ i₀ N) in
def Zf (s i : I) : Set X := {x | i ≠ i₀ ∧ (τ i).1 = s ∧ N i ≠ none ∧ x ∈ Y τ i₀ N i}

omit hN in
theorem Dsc.trans {s i t : I} (h1 : Dsc τ i₀ N s i) (h2 : Dsc τ i₀ N i t) : Dsc τ i₀ N s t := by
  induction h2 with
  | refl => exact h1
  | step t h0 h hd ih => exact .step t h0 h ih

omit hN in
theorem Zf_sub (s : I) : ⋃ i, Zf τ i₀ N s i ⊆ Y τ i₀ N s := by
  refine iUnion_subset ?_
  rintro i x ⟨h0, rfl, h, t, ht, hx⟩
  exact ⟨t, Dsc.trans (.step i h0 h .refl) ht, hx⟩

theorem Zf_lt [WellFoundedLT I] (hi₀ : ∀ i, i₀ ≤ i) (s i j : I) (hij : i < j) :
    ∀ x ∈ Zf τ i₀ N s i, ∀ y ∈ Zf τ i₀ N s j, x < y := by
  rintro x ⟨h0, rfl, h, t, ht, hx⟩ y ⟨h0', hs, h', t', ht', hy⟩
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨b', hb'⟩ := Option.ne_none_iff_exists'.1 h'
  obtain ⟨p, hp, hc, -⟩ := parent hN h0 hb
  obtain ⟨-, bt, hbt, hle⟩ := ht.le hN hb
  cases Option.some.inj (hx.symm.trans hbt)
  have h1 : gd b < gd b' := below hN hi₀ h0' hb' (hs ▸ hp.2.1) hij (hs ▸ hp.1.ne') hb
    (hc.good hN hp.2.2.1).2.1
  exact lt_of_le_of_lt hle (ht'.above hN hi₀ hb' hij hb h1 hy)

/-- Enough children are produced. -/
theorem children (hi₀ : ∀ i, i₀ ≤ i) (hroot : Good G e root)
    (hτ : ∀ s m i₁, ∃ i > i₁, τ i = (s, m)) {s : I} {g : X} {A : Set I} {c : I → Blk X I}
    (hs : N s = some (.node g A c)) {m : ℕ} (hA : ¬ {k | k ∈ A ∧ Kc f m (c k)}.Countable) (i₁ : I) :
    ∃ i > i₁, ∃ k ∈ A, N i = some (c k) ∧ Kc f m (c k) ∧ Y τ i₀ N i ⊆ Zf τ i₀ N s i := by
  obtain ⟨i, hi, hτi⟩ := hτ s m (max i₁ s)
  have hsi : s < i := (le_max_right _ _).trans_lt hi
  have h0 : i ≠ i₀ := fun h => (hi₀ s).not_gt (h ▸ hsi)
  have hV : V G e f τ i N (.node g A c) := by
    refine ⟨?_, ?_, good_all hN hroot hs, g, A, c, rfl, ?_⟩ <;> rw [hτi] <;> assumption
  obtain ⟨b, hb, ⟨g', A', c', hp, k, hk, rfl⟩, hK, -⟩ := ((hN i).2 h0).1 _ hV
  cases hp
  rw [hτi] at hK
  refine ⟨i, (le_max_left _ _).trans_lt hi, k, hk, hb, hK, fun x hx => ⟨h0, ?_, ?_, hx⟩⟩
  · rw [hτi]
  · rw [hb]; simp

variable [WellFoundedLT X] [WellFoundedLT I]

theorem type_rk (hIb : ∀ S : Set I, S.Countable → ∃ b, ∀ x ∈ S, x < b) (hi₀ : ∀ i, i₀ ≤ i)
    (hroot : Good G e root) (hτ : ∀ s m i₁, ∃ i > i₁, τ i = (s, m)) (n : ℕ) :
    ∀ s p, N s = some p → Rk n p → ω_ 1 ^ (n : Ordinal.{u}) ≤ tp (Y τ i₀ N s) := by
  induction n with
  | zero =>
    rintro s _ hs ⟨x, rfl⟩
    have : Nonempty (Y τ i₀ N s) := ⟨⟨x, s, .refl, hs⟩⟩
    rw [Nat.cast_zero, opow_zero, Order.one_le_iff_pos, pos_iff_ne_zero]
    exact Ordinal.type_ne_zero_of_nonempty _
  | succ n ih =>
    rintro s _ hs ⟨g, A, c, rfl, hA, hR⟩
    rw [Nat.cast_succ, opow_add_one]
    refine (assembly hIb (Zf τ i₀ N s) (Zf_lt hN hi₀ s) fun i₁ => ?_).trans (tp_mono (Zf_sub s))
    obtain ⟨i, hi, k, hk, hb, -, hY⟩ := children hN hi₀ hroot hτ hs (m := n + 1)
      (fun h => hA (cm h fun k hk => ⟨hk, n, le_rfl, hR k hk⟩)) i₁
    exact ⟨i, (ih i _ hb (hR k hk)).trans
      (tp_mono (hY.trans (subset_iUnion₂_of_subset i ⟨hi, le_rfl⟩ subset_rfl)))⟩

theorem type_top (hIb : ∀ S : Set I, S.Countable → ∃ b, ∀ x ∈ S, x < b) (hi₀ : ∀ i, i₀ ≤ i)
    (hroot : Good G e root) (hτ : ∀ s m i₁, ∃ i > i₁, τ i = (s, m)) (s : I) (p : Blk X I)
    (hs : N s = some p) (hp : Kf f univ p) : ω_ 1 ^ (ω + 1 : Ordinal.{u}) ≤ tp (Y τ i₀ N s) := by
  obtain ⟨g, A, c, rfl, hR, hA⟩ := hp
  rw [opow_add_one]
  refine (assembly hIb (Zf τ i₀ N s) (Zf_lt hN hi₀ s) fun i₁ => ?_).trans (tp_mono (Zf_sub s))
  have h1 : ∀ m : ℕ, ∃ i > i₁, ω_ 1 ^ (m : Ordinal.{u}) ≤ tp (Zf τ i₀ N s i) := fun m => by
    obtain ⟨i, hi, k, hk, hb, ⟨m', hm', hRk⟩, hY⟩ := children hN hi₀ hroot hτ hs (m := m + 1)
      (fun h => hA m trivial (cm h fun k hk => ⟨hk.1, f k, hk.2, hR k hk.1⟩)) i₁
    refine ⟨i, hi, ?_⟩
    refine (opow_le_opow_right (omega_pos 1) (Nat.cast_le.2 hm')).trans ?_
    exact (type_rk hN hIb hi₀ hroot hτ m' i _ hb hRk).trans (tp_mono hY)
  choose i hi h1 using h1
  obtain ⟨b, hb⟩ := hIb (range i) (countable_range i)
  refine ⟨b, (opow_le_of_isSuccLimit (omega_pos 1).ne' isSuccLimit_omega0).2 fun o ho => ?_⟩
  obtain ⟨m, rfl⟩ := lt_omega0.1 ho
  exact (h1 m).trans (tp_mono (subset_iUnion₂_of_subset (i m) ⟨hi m, (hb _ ⟨m, rfl⟩).le⟩ subset_rfl))

theorem type_root (hIb : ∀ S : Set I, S.Countable → ∃ b, ∀ x ∈ S, x < b) (hi₀ : ∀ i, i₀ ≤ i)
    (hroot : Good G e root) (hτ : ∀ s m i₁, ∃ i > i₁, τ i = (s, m)) {g : X} {c : I → Blk X I}
    (hrc : root = .node g univ c) (hc : ∀ i, Kf f univ (c i)) :
    ω_ 1 ^ (ω + 2 : Ordinal.{u}) ≤ tp (Y τ i₀ N i₀) := by
  have hs : N i₀ = some (.node g univ c) := hrc ▸ (hN i₀).1 rfl
  rw [show (ω + 2 : Ordinal.{u}) = ω + 1 + 1 by rw [add_assoc, one_add_one_eq_two], opow_add_one]
  refine (assembly hIb (Zf τ i₀ N i₀) (Zf_lt hN hi₀ i₀) fun i₁ => ?_).trans (tp_mono (Zf_sub i₀))
  have hu : ¬ {k | k ∈ (univ : Set I) ∧ Kc f 0 (c k)}.Countable := fun h => by
    obtain ⟨b, hb⟩ := hIb _ h
    exact lt_irrefl b (hb b ⟨trivial, hc b⟩)
  obtain ⟨i, hi, k, -, hb, hK, hY⟩ := children hN hi₀ hroot hτ hs hu i₁
  exact ⟨i, (type_top hN hIb hi₀ hroot hτ i _ hb hK).trans
    (tp_mono (hY.trans (subset_iUnion₂_of_subset i ⟨hi, le_rfl⟩ subset_rfl)))⟩

end Extract
end BHT

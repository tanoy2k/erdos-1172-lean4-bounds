import Erdos1172.BHTExtraction

/-! # `ω₂ → (ω₁ ^ (ω + 2), ω₁ + 2)²` under GCH, and Part 3 of Erdős #1172

The base relation is the case `κ = ω₁`, `k = 1`, `n = 2` (without the extra top point) of
Baumgartner–Hajnal–Todorčević 1993, Theorem 4.1. The proof here does not use forcing; it uses
`2 ^ ℵ₁ = ℵ₂` to enumerate all blocks. The relation and Part 3 were proved earlier by others; see
`AUDIT_BRIDGE.md`. -/

open Cardinal Ordinal Set
universe u

namespace BHT
open TailCalculus OrdinalPartition ExtensionTheorem

/-- There are at most `2 ^ #I` blocks. -/
theorem mk_blk {X I : Type u} (hX : ℵ₀ ≤ #X) (hI : #X ^ #I ≤ #X) (hI2 : (2 : Cardinal.{u}) ^ #I ≤ #X) :
    #(Blk X I) ≤ #X := by
  let β : X ⊕ (X × Set I) → Type u := Sum.elim (fun _ => PEmpty) fun _ => I
  let F : Blk X I → WType β := fun b => Blk.rec (motive := fun _ => WType β)
    (fun x => ⟨.inl x, PEmpty.elim⟩) (fun g A _ ih => ⟨.inr (g, A), ih⟩) b
  have hF : Function.Injective F := by
    intro a
    induction a with
    | pt x =>
      intro b h
      cases b with
      | pt y =>
        have h' : (Sum.inl x : X ⊕ X × Set I) = .inl y := congrArg (fun w => (WType.toSigma w).1) h
        rw [Sum.inl.inj h']
      | node g A c =>
        have h' : (Sum.inl x : X ⊕ X × Set I) = .inr (g, A) :=
          congrArg (fun w => (WType.toSigma w).1) h
        exact absurd h' (by simp)
    | node g A c ih =>
      intro b h
      cases b with
      | pt y =>
        have h' : (Sum.inr (g, A) : X ⊕ X × Set I) = .inl y :=
          congrArg (fun w => (WType.toSigma w).1) h
        exact absurd h' (by simp)
      | node g' A' c' =>
        have h' : (⟨.inr (g, A), fun i => F (c i)⟩ : WType β) = ⟨.inr (g', A'), fun i => F (c' i)⟩ := h
        rw [WType.mk.injEq] at h'
        obtain ⟨h1, h2⟩ := h'
        cases h1
        have h3 := eq_of_heq h2
        rw [show c = c' from funext fun i => ih i (congrFun h3 i)]
  refine (mk_le_of_injective hF).trans (WType.cardinalMk_le_of_le' ?_)
  have h1 : ∀ a, #X ^ lift.{u} #(β a) ≤ #X := by
    rintro (x | x)
    · simp only [β, Sum.elim_inl, mk_pempty, Cardinal.lift_zero, power_zero]
      exact one_lt_aleph0.le.trans hX
    · simpa [β] using hI
  refine (sum_le_sum _ (fun _ => #X) h1).trans ?_
  rw [sum_const, mk_sum, mk_prod, mk_set]
  simp only [Cardinal.lift_id]
  have h2 : #X * 2 ^ #I ≤ #X := (mul_le_mul_right hI2 _).trans (mul_eq_self hX).le
  exact (mul_le_mul_left ((add_le_add le_rfl h2).trans (add_eq_self hX).le) _).trans
    (mul_eq_self hX).le

/-- The base relation, for `2 ^ ℵ₀ = ℵ₁` and `2 ^ ℵ₁ = ℵ₂`. -/
theorem base (h0 : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ_ 1)
    (h1 : (2 : Cardinal.{u}) ^ ℵ_ (1 : Ordinal.{u}) = ℵ_ 2) :
    _root_.OrdinalRamsey (ω_ 2) (ω_ 1 ^ (ω + 2 : Ordinal.{u})) (ω_ 1 + 2) := by
  have e2 : (Order.succ (ℵ_ (1 : Ordinal.{u}))).ord = ω_ 2 := by
    rw [StationaryPattern.succ_one, ord_aleph]
  have e1 : (Order.succ (ℵ₀ : Cardinal.{u})).ord = ω_ 1 := by rw [ExtensionTheorem.succ_aleph0, ord_aleph]
  rw [← e2]
  intro red blue hc
  obtain rfl : blue = redᶜ := hc.compl_eq.symm
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hr0, hb0⟩ := hcon
  have ha1 : ℵ₀ ≤ ℵ_ (1 : Ordinal.{u}) := aleph0_le_aleph 1
  let X : Type u := (Order.succ (ℵ_ (1 : Ordinal.{u}))).ord.ToType
  let I : Type u := (ℵ_ (1 : Ordinal.{u})).ord.ToType
  have hreg1 : (ℵ_ (1 : Ordinal.{u})).IsRegular := ExtensionTheorem.succ_aleph0.{u} ▸ isRegular_succ le_rfl
  have : IsRegularCardinalOrder X := ManyTop.regularOrder (isRegular_succ ha1)
  have : IsRegularCardinalOrder I := ManyTop.regularOrder hreg1
  have hXm : #X = Order.succ (ℵ_ 1) := mk_ord_toType _
  have hIm : #I = ℵ_ 1 := mk_ord_toType _
  have hX : ℵ₀ < #X := by rw [hXm]; exact ha1.trans_lt (Order.lt_succ _)
  have hIX' : #I < #X := by rw [hXm, hIm]; exact Order.lt_succ _
  have hI0 : ℵ₀ < #I := by rw [hIm]; exact aleph0_lt_aleph_one
  have hX2 : #X = 2 ^ #I := by rw [hXm, hIm, h1, StationaryPattern.succ_one]
  have hS : ∀ b : X, #{F : Set X // F ⊆ Iio b ∧ #F < Order.succ ℵ₀} < #X :=
    mk_small_subsets le_rfl ((natCast_le_aleph0 (n := 2)).trans ha1) hXm
      (by rw [← h0, ← power_mul, mul_eq_self le_rfl])
  have hIc : ∀ i : I, (Iic i).Countable := fun i => by
    rw [← le_aleph0_iff_set_countable, ← Order.lt_succ_iff]
    exact lt_of_lt_of_eq (EndpointObstruction.mk_Iic_lt (W := I) hI0.le typeLT_eq i)
      (hIm.trans ExtensionTheorem.succ_aleph0.symm)
  have hIb : ∀ S : Set I, S.Countable → ∃ b, ∀ x ∈ S, x < b := fun S hS => by
    obtain ⟨b, hb⟩ := exists_bound (X := I) (ι := S)
      ((le_aleph0_iff_set_countable.2 hS).trans_lt hI0) fun x => x.1
    exact ⟨b, fun x hx => hb ⟨x, hx⟩⟩
  have hIne : Nonempty I := ⟨(hIb ∅ countable_empty).choose⟩
  have hIX : ∀ β : X, ∃ ν : X → I, InjOn ν (Iio β) := fun β => by
    classical
    have : #(Iio β) ≤ #I :=
      (Order.lt_succ_iff.1 (lt_of_lt_of_eq (mk_Iio_lt' hX β) hXm)).trans hIm.ge
    obtain ⟨φ⟩ := (Cardinal.le_def _ _).1 this
    refine ⟨fun x => if h : x < β then φ ⟨x, h⟩ else Classical.arbitrary I, fun x hx y hy hxy => ?_⟩
    simp only [mem_Iio.1 hx, mem_Iio.1 hy, dite_true] at hxy
    exact congrArg Subtype.val (φ.injective hxy)
  obtain ⟨e, he⟩ : ∃ e : Req X I → X, Function.Injective e := by
    have hb : #(Blk X I) ≤ #X := mk_blk hX.le
      (by rw [hX2, ← power_mul, mul_eq_self hI0.le]) hX2.ge
    have : #(Req X I) ≤ #X := by
      rw [mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact (add_le_add le_rfl hb).trans (add_eq_self hX.le).le
    obtain ⟨φ⟩ := (Cardinal.le_def _ _).1 this
    exact ⟨φ, φ.injective⟩
  have hr : ∀ S : Set X, red.IsClique S → #S < #X := fun S hS => by
    by_contra! h
    obtain ⟨T, hT, ht⟩ := exists_subset_tp S (a := ω_ 1 ^ (ω + 2 : Ordinal.{u})) (by
      refine head3_lt.le.trans ?_
      rw [← e2, ord_le, tp, card_type, ← hXm]; exact h)
    exact hr0 ⟨T, hS.subset hT, ht⟩
  have hb : ¬ Has redᶜ ((Order.succ (ℵ₀ : Cardinal.{u})).ord + 2) (univ : Set X) := by
    rintro ⟨S, -, hS, ht⟩
    exact hb0 ⟨S, hS, by rw [← e1]; exact ht⟩
  have hκX : Order.succ ℵ₀ < #X := by rw [ExtensionTheorem.succ_aleph0, ← hIm]; exact hIX'
  -- scheduling
  obtain ⟨E⟩ : Nonempty (I ≃ (I × ℕ) × I) := by
    refine Cardinal.eq.1 ?_
    simp only [mk_prod, Cardinal.lift_id, Cardinal.lift_uzero, mk_nat, Cardinal.lift_aleph0]
    rw [mul_aleph0_eq hI0.le, mul_eq_self hI0.le]
  let τ : I → I × ℕ := fun i => (E i).1
  have hfib : ∀ s m, ¬ {i | τ i = (s, m)}.Countable := fun s m h => by
    have h2 : (univ : Set I).Countable :=
      MapsTo.countable_of_injOn (f := fun i => E.symm ((s, m), i)) (t := {i | τ i = (s, m)})
        (fun i _ => by simp [τ]) (fun i _ j _ hij => by simpa using hij) h
    obtain ⟨b, hb⟩ := hIb _ h2
    exact lt_irrefl b (hb b trivial)
  have hτ : ∀ s m i₁, ∃ i > i₁, τ i = (s, m) := fun s m i₁ => by
    by_contra! h
    exact hfib s m ((hIc i₁).mono fun i hi => not_lt.1 fun h' => h i h' hi)
  let f : I → ℕ := fun i => (τ i).2
  have hf : ∀ m, ¬ {i | m ≤ f i}.Countable := fun m h =>
    hfib (Classical.arbitrary I) m (h.mono fun i hi => by
      have : τ i = _ := hi
      simp [f, this])
  let i₀ : I := (wellFounded_lt (α := I)).min univ ⟨Classical.arbitrary I, trivial⟩
  have hi₀ : ∀ i, i₀ ≤ i := fun i => not_lt.1 ((wellFounded_lt (α := I)).not_lt_min univ trivial)
  -- the rank induction
  let W : Set X := {y | Order.cof (Iio y) = Order.succ ℵ₀}
  have hW : IsStationary W := isStationary_cof (isRegular_succ le_rfl) hκX
  have hcof : ∀ a ∈ W, Order.succ ℵ₀ ≤ Order.cof (Iio a) := fun a ha => ge_of_eq ha
  have hRk : ∀ n, PK red e W (Rk n) := fun n => by
    induction n with
    | zero => exact pk_zero hX hκX hb W
    | succ n ih =>
      have huniv : ¬ {i : I | n ≤ n}.Countable := fun h =>
        hf 0 (h.mono fun _ _ => le_refl n)
      have := kstep hX hIX' hS hr hb hIc hIX he hcof (fun _ : I => n) {n} ⟨n, rfl⟩
        (by rintro m rfl; exact huniv) fun _ => ih
      intro T hTW hT
      obtain ⟨b, h1, ⟨g, A, c, rfl, h2, h3⟩, h4⟩ := this T hTW hT
      exact ⟨_, h1, ⟨g, A, c, rfl, fun h => h3 n rfl (h.mono fun i hi => hi.1), h2⟩, h4⟩
  have htop : PK red e W (Kf f univ) :=
    kstep hX hIX' hS hr hb hIc hIX he hcof f univ ⟨0, trivial⟩ (fun m _ => hf m) fun i => hRk _
  obtain ⟨T', -, hT', h⟩ := build hX hIX' hS hIc hIX he hcof (fun _ : I => htop) subset_rfl hW
  obtain ⟨β, hβ⟩ := hT'.nonempty
  obtain ⟨c, hcK, hgood⟩ := h β hβ
  -- extraction
  obtain ⟨N, hN⟩ := rec_choice (Step red e f τ i₀ (.node β univ c))
    (step_congr red e f τ i₀ _) (exists_step red e f τ i₀ _ fun i =>
      (hIc i).mono fun _ h => (mem_Iio.1 h).le)
  obtain ⟨T, hT, ht⟩ := exists_subset_tp _ (type_root hN hIb hi₀ hgood hτ rfl hcK)
  exact hr0 ⟨T, (Y_clique hN hi₀ i₀).subset hT, ht⟩

/-- **Erdős Problem 1172, Part 3**, at the upstream statement. The upstream name
`Erdos1172.erdos_1172.part3` is taken by the separately written `Erdos1172.BHTBaseRelation`, so that
both modules can be imported together. -/
theorem part3 : Cardinal.GCH → _root_.OrdinalRamsey (ω_ 2) (ω_ 1 ^ (ω + 2) + 2) (ω_ 1 + 2) := fun h =>
  part3_of_base h (base (gch_arith h).1 (gch_arith h).2)

end BHT

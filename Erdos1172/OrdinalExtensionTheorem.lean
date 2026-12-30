import Erdos1172.OrdinalTailCalculus
import Erdos1172.StationaryWitnessCompression
import Erdos1172.EndpointObstruction

/-!
# The ordinal extension theorem (Erdős #1172, thread A, iteration 7)

The theorem and its proof idea are due to D. Seijo (`PROOF.md`, Theorem 2, in
github.com/palmentropyc/erdos-1172, written with Claude). This file is a formalization written here
from the restated argument in `OrdinalTailSettlement.md`, §2; the Lean source of that repository has
no licence and was not used. Two changes: reflection is obtained from Fodor's lemma, and the
transfinite block construction is an abstract greedy lemma.

`G` is the red graph on a well-order `X` of regular type, `Gᶜ` the blue one. If every large subset has
a red `ρ` or a blue `κ + ν`, then `X` has a red `ρ + μ` or a blue `κ + ν`, provided `ρ` is indivisible
into fewer than `θ` pieces and `μ`, `ν`, `|μ| ^ |ν|` are below `θ`.
-/

open Cardinal Ordinal Set
universe u

namespace ExtensionTheorem
open TailCalculus OrdinalPartition

variable {X : Type u} [LinearOrder X] [WellFoundedLT X]

/-- `A` contains a clique of `G` of order type `ρ`. -/
def Has (G : SimpleGraph X) (ρ : Ordinal.{u}) (A : Set X) : Prop :=
  ∃ S ⊆ A, G.IsClique S ∧ tp S = ρ

theorem Has.mono {G : SimpleGraph X} {ρ : Ordinal.{u}} {A B : Set X} (h : Has G ρ A)
    (hAB : A ⊆ B) : Has G ρ B := h.imp fun _ hS => ⟨hS.1.trans hAB, hS.2⟩

theorem Has.of_le {G : SimpleGraph X} {ρ : Ordinal.{u}} {A S : Set X} (hA : S ⊆ A)
    (hS : G.IsClique S) (h : ρ ≤ tp S) : Has G ρ A := by
  obtain ⟨T, hT, ht⟩ := exists_subset_tp S h
  exact ⟨T, hT.trans hA, hS.subset hT, ht⟩

theorem Has.type_mono {G : SimpleGraph X} {ρ σ : Ordinal.{u}} {A : Set X} (h : Has G σ A)
    (hρ : ρ ≤ σ) : Has G ρ A := by
  obtain ⟨S, hS, hc, rfl⟩ := h
  exact Has.of_le hS hc hρ

/-- Gluing a later clique completely joined to an earlier one. -/
theorem Has.glue {G : SimpleGraph X} {ρ σ : Ordinal.{u}} {A K : Set X} (h : Has G ρ A)
    (hK : G.IsClique K) (hKt : tp K = σ) (hj : ∀ x ∈ A, ∀ k ∈ K, x < k ∧ G.Adj x k) :
    Has G (ρ + σ) univ := by
  obtain ⟨S, hS, hc, rfl⟩ := h
  refine ⟨S ∪ K, subset_univ _, ?_, by
    rw [tp_union fun x hx y hy => (hj x (hS hx) y hy).1, hKt]⟩
  rintro x (hx | hx) y (hy | hy) hxy
  · exact hc hx hy hxy
  · exact (hj x (hS hx) y hy).2
  · exact (hj y (hS hy) x hx).2.symm
  · exact hK hx hy hxy

/-- Splitting a set of type at least `ρ` into fewer than `θ` pieces leaves a piece of type at least
`ρ`: the relation `ρ → (ρ)¹_σ` for `σ < θ`. -/
def Indivisible (X : Type u) [LinearOrder X] [WellFoundedLT X] (ρ : Ordinal.{u})
    (θ : Cardinal.{u}) : Prop :=
  ∀ S : Set X, ρ ≤ tp S → ∀ ι : Type u, #ι < θ → ∀ D : ι → Set X, S ⊆ ⋃ j, D j →
    ∃ j, ρ ≤ tp (S ∩ D j)

theorem Indivisible.mono {ρ : Ordinal.{u}} {θ θ' : Cardinal.{u}} (h : Indivisible X ρ θ')
    (hθ : θ ≤ θ') : Indivisible X ρ θ := fun S hS ι hι => h S hS ι (hι.trans_le hθ)

theorem indivisible_ord {κ : Cardinal.{u}} (hκ : κ.IsRegular) : Indivisible X κ.ord κ := by
  intro S hS ι hι D hD
  by_contra! hcon
  have h1 : #(⋃ j, S ∩ D j : Set X) < κ :=
    (card_iUnion_lt_iff_forall_of_isRegular hκ hι).2 fun j => card_lt_of_tp_lt (hcon j)
  rw [← inter_iUnion, inter_eq_left.2 hD] at h1
  exact (by simpa using ord_le.1 hS : κ ≤ #S).not_gt h1

/-- Powers of `ω` are finitely indivisible. -/
theorem indivisible_opow (e : Ordinal.{u}) : Indivisible X (ω ^ e) ℵ₀ := by
  classical
  intro S hS ι hι D hD
  have := mk_lt_aleph0_iff.1 hι
  have := Fintype.ofFinite ι
  have key : ∀ F : Finset ι, ∀ S : Set X, ω ^ e ≤ tp S → S ⊆ (⋃ j ∈ F, D j) →
      ∃ j, ω ^ e ≤ tp (S ∩ D j) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro S hS hD
      have h0 : S = ∅ := by simpa using hD
      subst h0
      have h1 : (tp (∅ : Set X)) = 0 := by simp [tp]
      rw [h1] at hS
      exact absurd hS (opow_pos _ omega0_pos).not_ge
    | insert a F _ ih =>
      intro S hS hD
      rw [Finset.set_biUnion_insert] at hD
      rcases indecomposable e S (S ∩ D a) (S ∩ ⋃ j ∈ F, D j)
        (fun x hx => (hD hx).imp (fun h => ⟨hx, h⟩) fun h => ⟨hx, h⟩) hS with h | h
      · exact ⟨a, h⟩
      · obtain ⟨j, hj⟩ := ih _ h inter_subset_right
        exact ⟨j, hj.trans (tp_mono (inter_subset_inter_left _ inter_subset_left))⟩
  exact key Finset.univ S hS (by simpa using hD)

theorem not_has_iUnion {G : SimpleGraph X} {ρ : Ordinal.{u}} {θ : Cardinal.{u}}
    (hI : Indivisible X ρ θ) {ι : Type u} (hι : #ι < θ) {P : ι → Set X}
    (hP : ∀ j, ¬ Has G ρ (P j)) : ¬ Has G ρ (⋃ j, P j) := by
  rintro ⟨S, hS, hc, ht⟩
  obtain ⟨j, hj⟩ := hI S ht.ge ι hι P hS
  exact hP j (Has.of_le inter_subset_right (hc.subset inter_subset_left) hj)

/-- `A` is covered by a set without red `ρ` and a set without blue `σ`. -/
def Small (G : SimpleGraph X) (ρ σ : Ordinal.{u}) (A : Set X) : Prop :=
  ∃ P Q, A ⊆ P ∪ Q ∧ ¬ Has G ρ P ∧ ¬ Has Gᶜ σ Q

theorem Small.iUnion {G : SimpleGraph X} {ρ σ : Ordinal.{u}} {θ : Cardinal.{u}}
    (h1 : Indivisible X ρ θ) (h2 : Indivisible X σ θ) {ι : Type u} (hι : #ι < θ) {A : ι → Set X}
    (hA : ∀ j, Small G ρ σ (A j)) : Small G ρ σ (⋃ j, A j) := by
  choose P Q h hP hQ using hA
  refine ⟨⋃ j, P j, ⋃ j, Q j, ?_, not_has_iUnion h1 hι hP, not_has_iUnion h2 hι hQ⟩
  refine iUnion_subset fun j x hx => (h j hx).imp ?_ ?_ <;>
    exact fun hx => mem_iUnion.2 ⟨j, hx⟩

omit [WellFoundedLT X] in
theorem not_has_empty {G : SimpleGraph X} [WellFoundedLT X] {ρ : Ordinal.{u}} (hρ : 0 < ρ) :
    ¬ Has G ρ ∅ := by
  rintro ⟨S, hS, -, rfl⟩
  rw [subset_empty_iff.1 hS] at hρ
  simp [tp] at hρ

theorem has_of_not_small {G : SimpleGraph X} {ρ σ : Ordinal.{u}} (hρ : 0 < ρ) (hσ : 0 < σ)
    {A : Set X} (h : ¬ Small G ρ σ A) : Has G ρ A ∧ Has Gᶜ σ A := by
  constructor <;> by_contra hc
  · exact h ⟨A, ∅, by simp, hc, not_has_empty hσ⟩
  · exact h ⟨∅, A, by simp, not_has_empty hρ, hc⟩

omit [LinearOrder X] [WellFoundedLT X] in
/-- **Greedy blocks.** Along a well-order `J` either a step is possible at every stage, or the
construction stops at some stage. -/
theorem greedy {J : Type u} [LinearOrder J] [WellFoundedLT J] (S : Set X → Set X → Prop) :
    ∃ K : J → Set X, (∀ j, S (⋃ i : Iio j, K i.1) (K j)) ∨
      ∃ j, (∀ i < j, S (⋃ i' : Iio i, K i'.1) (K i)) ∧ ¬ ∃ Y, S (⋃ i : Iio j, K i.1) Y := by
  classical
  let g : Set X → Set X := fun U => if h : ∃ Y, S U Y then h.choose else ∅
  have hg : ∀ U, (∃ Y, S U Y) → S U (g U) := fun U h => by
    simp only [g, dite_eq_left h]; exact h.choose_spec
  let K : J → Set X := WellFounded.fix (wellFounded_lt (α := J))
    fun j ih => g (⋃ i : Iio j, ih i.1 i.2)
  have hK : ∀ j, K j = g (⋃ i : Iio j, K i.1) := fun j => WellFounded.fix_eq _ _ _
  refine ⟨K, or_iff_not_imp_left.2 fun hcon => ?_⟩
  have hne : {j | ¬ ∃ Y, S (⋃ i : Iio j, K i.1) Y}.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at h
    exact hcon fun j => by rw [hK j]; exact hg _ (not_not.1 (h j))
  obtain ⟨j, hj, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := J)) _ hne
  refine ⟨j, fun i hi => ?_, hj⟩
  rw [hK i]
  exact hg _ (not_not.1 fun h => hmin i h hi)

section Regular

variable [IsRegularCardinalOrder X]

/-- **Reflection.** Small sets `L a` below the points `a` of cofinality at least `κ` are equal for
stationarily many `a`. -/
theorem reflect (hX : ℵ₀ < #X) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hS : ∀ b : X, #{F : Set X // F ⊆ Iio b ∧ #F < κ} < #X) {W : Set X} (hW : IsStationary W)
    (hcof : ∀ a ∈ W, κ ≤ Order.cof (Iio a)) (L : X → Set X)
    (hL : ∀ a, L a ⊆ Iio a ∧ #(L a) < κ) :
    ∃ T ⊆ W, IsStationary T ∧ ∃ L₀, ∀ a ∈ T, L a = L₀ := by
  classical
  have h0 : ∀ b : X, (∅ : Set X) ⊆ Iio b ∧ #(∅ : Set X) < κ := fun b =>
    ⟨empty_subset _, by simpa using aleph0_pos.trans_le hκ⟩
  have h2 : ∀ a, ∃ b, a ∈ W → b < a ∧ L a ⊆ Iio b := by
    intro a
    by_cases ha : a ∈ W
    swap; · exact ⟨a, fun h => absurd h ha⟩
    obtain ⟨b, hb, h⟩ := exists_common_cut (ι := L a) ((hL a).2.trans_le (hcof a ha))
      (fun x => x.1) fun x => (hL a).1 x.2
    exact ⟨b, fun _ => ⟨hb, fun x hx => h ⟨x, hx⟩⟩⟩
  choose f hf using h2
  obtain ⟨b, hb⟩ := exists_isStationary_preimage_singleton
    (by rw [Order.cof_eq_cardinalMk]; exact hX.ne') hW (fun a ha => (hf a ha).1)
  let g : X → {F : Set X // F ⊆ Iio b ∧ #F < κ} := fun a =>
    if h : L a ⊆ Iio b ∧ #(L a) < κ then ⟨L a, h⟩ else ⟨∅, h0 b⟩
  obtain ⟨E, hE⟩ := exists_stationary_fibre hX hb (hS b) g
  refine ⟨W ∩ f ⁻¹' {b} ∩ g ⁻¹' {E}, fun a ha => ha.1.1, hE, E.1, ?_⟩
  rintro a ⟨⟨ha, hab⟩, haE⟩
  have hab : f a = b := hab
  have haE : g a = E := haE
  have hc : L a ⊆ Iio b ∧ #(L a) < κ := ⟨hab ▸ (hf a ha).2, (hL a).2⟩
  rw [← haE]
  simp only [g, dite_eq_left hc]

theorem typeLT_eq : typeLT X = (#X).ord := (ord_cardinalMk (α := X)).symm

/-- Removing an initial segment keeps full size. -/
theorem mk_tail (hX : ℵ₀ < #X) {T : Set X} (hT : #X ≤ #T) (b : X) : #X ≤ #{t ∈ T | b < t} := by
  by_contra! h
  have h1 : #(Iic b) < #X := EndpointObstruction.mk_Iic_lt hX.le typeLT_eq b
  refine (add_lt_of_lt hX.le h h1).not_ge (hT.trans ((mk_le_mk_of_subset ?_).trans (mk_union_le _ _)))
  intro t ht
  exact (lt_or_ge b t).imp (fun h => ⟨ht, h⟩) fun h => h

variable {G : SimpleGraph X} {κ θ : Cardinal.{u}} {ρ μ ν : Ordinal.{u}}

/-- Earlier blue neighbours. -/
def Bl (G : SimpleGraph X) (a : X) : Set X := {b | b < a ∧ Gᶜ.Adj b a}

omit [IsRegularCardinalOrder X] in
/-- A set that is not small excludes `ν` many mutually blue red blocks of type `μ` above it. -/
theorem no_block_sequence (hθ0 : ℵ₀ ≤ θ) (hθκ : θ ≤ κ) (hκ : κ.IsRegular) (hρ0 : 0 < ρ)
    (hνθ : ν.card < θ) (hμν : μ.card ^ ν.card < θ) (hI : Indivisible X ρ θ)
    (hr : ¬ Has G (ρ + μ) univ) (hb : ¬ Has Gᶜ (κ.ord + ν) univ) {a₀ : X}
    (h0 : ¬ Small G ρ κ.ord (Iio a₀)) :
    ¬ ∃ K : ν.ToType → Set X, ∀ j, K j ⊆ Ici a₀ ∧ G.IsClique (K j) ∧ tp (K j) = μ ∧
      ∀ i < j, ∀ x ∈ K i, ∀ y ∈ K j, x < y ∧ Gᶜ.Adj x y := by
  rintro ⟨K, hK⟩
  have hκ0 : 0 < κ.ord := by
    rw [← ord_zero, ord_lt_ord]; exact aleph0_pos.trans_le hκ.aleph0_le
  let D : ν.ToType ⊕ (∀ j, K j) → Set X := Sum.elim
    (fun j => {x | x < a₀ ∧ ∀ k ∈ K j, G.Adj x k})
    (fun f => {x | x < a₀ ∧ ∀ j, Gᶜ.Adj x (f j)})
  have hcov : Iio a₀ ⊆ ⋃ o, D o := by
    intro x hx
    by_cases h : ∃ j, ∀ k ∈ K j, G.Adj x k
    · obtain ⟨j, hj⟩ := h
      exact mem_iUnion.2 ⟨.inl j, hx, hj⟩
    · push Not at h
      choose f hf hf' using h
      refine mem_iUnion.2 ⟨.inr fun j => ⟨f j, hf j⟩, hx, fun j => ?_⟩
      rw [SimpleGraph.compl_adj]
      exact ⟨(lt_of_lt_of_le hx ((hK j).1 (hf j))).ne, hf' j⟩
  have hcard : #(ν.ToType ⊕ (∀ j, K j)) < θ := by
    have h1 : #(∀ j, K j) = μ.card ^ ν.card := by
      rw [mk_pi]
      have : (fun j => #(K j)) = fun _ => μ.card := funext fun j => by
        rw [← (hK j).2.2.1]; simp [tp]
      rw [this, prod_const', mk_toType]
    rw [mk_sum, Cardinal.lift_id, Cardinal.lift_id, h1, mk_toType]
    exact add_lt_of_lt hθ0 hνθ hμν
  obtain ⟨o, ho⟩ : ∃ o, ¬ Small G ρ κ.ord (D o) := by
    by_contra! hc
    obtain ⟨P, Q, h, h'⟩ := Small.iUnion hI ((indivisible_ord hκ).mono hθκ) hcard hc
    exact h0 ⟨P, Q, hcov.trans h, h'⟩
  obtain ⟨hR, hB⟩ := has_of_not_small hρ0 hκ0 ho
  rcases o with j | f
  · exact hr (hR.glue (hK j).2.1 (hK j).2.2.1 fun x hx k hk =>
      ⟨lt_of_lt_of_le hx.1 ((hK j).1 hk), hx.2 k hk⟩)
  · have hf : StrictMono fun j => (f j).1 := fun i j hij =>
      ((hK j).2.2.2 i hij _ (f i).2 _ (f j).2).1
    refine hb (hB.glue (K := range fun j => (f j).1) ?_ ?_ ?_)
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      rcases lt_trichotomy i j with h | rfl | h
      · exact ((hK j).2.2.2 i h _ (f i).2 _ (f j).2).2
      · exact absurd rfl hne
      · exact ((hK i).2.2.2 j h _ (f j).2 _ (f i).2).2.symm
    · exact (hf.orderIso _).ordinalType_congr.symm.trans (type_toType ν)
    · rintro x hx _ ⟨j, rfl⟩
      exact ⟨lt_of_lt_of_le hx.1 ((hK j).1 (f j).2), hx.2 j⟩

/-- **The reservoir.** A large set `E` and a large `T ⊆ E` such that no earlier blue neighbourhood of
a point of `T` has a red `ρ` inside `E`. -/
theorem exists_reservoir (hX : ℵ₀ < #X) (hκ : κ.IsRegular) (hκX : κ < #X)
    (hS : ∀ b : X, #{F : Set X // F ⊆ Iio b ∧ #F < κ} < #X) (hθ0 : ℵ₀ ≤ θ) (hθκ : θ ≤ κ)
    (hμ0 : 0 < μ) (hμρ : μ ≤ ρ) (hμθ : μ.card < θ) (hνθ : ν.card < θ)
    (hμν : μ.card ^ ν.card < θ) (hI : Indivisible X ρ θ)
    (hr : ¬ Has G (ρ + μ) univ) (hb : ¬ Has Gᶜ (κ.ord + ν) univ) :
    ∃ E T : Set X, T ⊆ E ∧ #X ≤ #T ∧ ∀ a ∈ T, ¬ Has G ρ (E ∩ Bl G a) := by
  classical
  have hW := isStationary_cof (X := X) hκ hκX
  by_cases hsm : ∀ a : X, Small G ρ κ.ord (Iio a)
  · choose P Q hPQ hP hQ using hsm
    have hM : ∀ a, ∃ L, Maximal (· ∈ {S : Set X | S ⊆ Q a ∩ Bl G a ∧ Gᶜ.IsClique S}) L := by
      intro a
      refine zorn_subset _ fun c hc hch => ⟨⋃₀ c, ⟨sUnion_subset fun s hs => (hc hs).1, ?_⟩,
        fun s => subset_sUnion_of_mem⟩
      rintro x ⟨s, hs, hx⟩ y ⟨r, hr, hy⟩ hxy
      rcases hch.total hs hr with h | h
      · exact (hc hr).2 (h hx) hy hxy
      · exact (hc hs).2 hx (h hy) hxy
    choose L hL using hM
    have hLκ : ∀ a, #(L a) < κ := fun a => by
      by_contra! h
      exact hQ a (Has.of_le (fun x hx => ((hL a).prop.1 hx).1) (hL a).prop.2
        (by rw [ord_le]; simpa [tp] using h))
    obtain ⟨T, -, hT, L₀, hTL⟩ := reflect hX hκ.aleph0_le hS hW (fun a ha => ha.ge) L
      fun a => ⟨fun x hx => ((hL a).prop.1 hx).2.1, hLκ a⟩
    refine ⟨{b | ∀ l ∈ L₀, l < b ∧ Gᶜ.Adj l b}, T, fun a ha l hl => ?_, mk_of_isStationary hT,
      fun a ha hh => hP a (hh.mono ?_)⟩
    · rw [← hTL a ha] at hl
      exact ((hL a).prop.1 hl).2
    · rintro b ⟨hbE, hba⟩
      refine (hPQ a hba.1).resolve_right fun hbQ => ?_
      rw [mem_ofPred_eq, ← hTL a ha] at hbE
      have h1 : insert b (L a) ∈ {S : Set X | S ⊆ Q a ∩ Bl G a ∧ Gᶜ.IsClique S} :=
        ⟨insert_subset ⟨hbQ, hba⟩ (hL a).prop.1,
          (hL a).prop.2.insert fun l hl _ => (hbE l hl).2.symm⟩
      exact lt_irrefl b (hbE b ((hL a).le_of_ge h1 (subset_insert _ _) (mem_insert _ _))).1
  · push Not at hsm
    obtain ⟨a₀, ha₀⟩ := hsm
    have hno := no_block_sequence hθ0 hθκ hκ (hμ0.trans_le hμρ) hνθ hμν hI hr hb ha₀
    let St : X → Set X → Set X → Prop := fun a U K =>
      K ⊆ Ici a₀ ∩ Bl G a ∧ G.IsClique K ∧ tp K = μ ∧ ∀ x ∈ U, ∀ y ∈ K, x < y ∧ Gᶜ.Adj x y
    have hM : ∀ a, ∃ L : Set X, L ⊆ Ici a₀ ∩ Bl G a ∧ #L < κ ∧ ¬ ∃ Y, St a L Y := by
      intro a
      obtain ⟨K, hK | ⟨j, hj, hstop⟩⟩ := greedy (J := ν.ToType) (St a)
      · exact absurd ⟨K, fun j => ⟨fun x hx => ((hK j).1 hx).1, (hK j).2.1, (hK j).2.2.1,
          fun i hi x hx => (hK j).2.2.2 x (mem_iUnion.2 ⟨⟨i, hi⟩, hx⟩)⟩⟩ hno
      · refine ⟨⋃ i : Iio j, K i.1, iUnion_subset fun i => (hj i i.2).1, ?_, hstop⟩
        refine (card_iUnion_lt_iff_forall_of_isRegular hκ ?_).2 fun i => ?_
        · exact (mk_set_le _).trans_lt (by rw [mk_toType]; exact hνθ.trans_le hθκ)
        · have : #(K i) = μ.card := by rw [← (hj i i.2).2.2.1]; simp [tp]
          rw [this]; exact hμθ.trans_le hθκ
    choose L hL hLκ hstop using hM
    obtain ⟨T, -, hT, L₀, hTL⟩ := reflect hX hκ.aleph0_le hS hW (fun a ha => ha.ge) L
      fun a => ⟨fun x hx => (hL a hx).2.1, hLκ a⟩
    refine ⟨{b | a₀ ≤ b ∧ ∀ l ∈ L₀, l < b ∧ Gᶜ.Adj l b}, {t ∈ T | a₀ < t}, ?_,
      mk_tail hX (mk_of_isStationary hT) a₀, ?_⟩
    · rintro a ⟨ha, haa⟩
      refine ⟨haa.le, fun l hl => ?_⟩
      rw [← hTL a ha] at hl
      exact (hL a hl).2
    · rintro a ⟨ha, -⟩ hh
      obtain ⟨Y, hY, hYc, hYt⟩ := hh.type_mono hμρ
      refine hstop a ⟨Y, fun y hy => ⟨(hY hy).1.1, (hY hy).2⟩, hYc, hYt, fun x hx y hy => ?_⟩
      rw [hTL a ha] at hx
      exact (hY hy).1.2 x hx

/-- **Extension theorem** (Seijo). -/
theorem extension (hX : ℵ₀ < #X) (hκ : κ.IsRegular) (hκX : κ < #X)
    (hS : ∀ b : X, #{F : Set X // F ⊆ Iio b ∧ #F < κ} < #X) (hθ0 : ℵ₀ ≤ θ) (hθκ : θ ≤ κ)
    (hμ0 : 0 < μ) (hμρ : μ ≤ ρ) (hρX : ρ.card < #X) (hμθ : μ.card < θ) (hνθ : ν.card < θ)
    (hμν : μ.card ^ ν.card < θ) (hI : Indivisible X ρ θ)
    (hbase : ∀ E : Set X, #X ≤ #E → Has G ρ E ∨ Has Gᶜ (κ.ord + ν) E) :
    Has G (ρ + μ) univ ∨ Has Gᶜ (κ.ord + ν) univ := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hr, hb⟩ := hcon
  have hbase' : ∀ E : Set X, #X ≤ #E → Has G ρ E := fun E hE =>
    (hbase E hE).resolve_right fun h => hb (h.mono (subset_univ _))
  obtain ⟨E, T, hTE, hT, hred⟩ := exists_reservoir hX hκ hκX hS hθ0 hθκ hμ0 hμρ hμθ hνθ hμν hI hr hb
  obtain ⟨H, hHE, hHc, hHt⟩ := hbase' E (hT.trans (mk_le_mk_of_subset hTE))
  have hHX : #H < Order.cof X := by
    rw [Order.cof_eq_cardinalMk]
    have : #H = ρ.card := by rw [← hHt]; simp [tp]
    rwa [this]
  obtain ⟨b, hbH⟩ : ∃ b, ∀ h ∈ H, h < b := by
    obtain ⟨b, hb⟩ := not_isCofinal_iff.1 fun h => (Order.cof_le h).not_gt hHX
    exact ⟨b, fun h hh => hb h hh⟩
  obtain ⟨K, hKT, hKc, hKt⟩ := (hbase' _ (mk_tail hX hT b)).type_mono hμρ
  have hlt : ∀ x ∈ H, ∀ k ∈ K, x < k := fun x hx k hk => (hbH x hx).trans (hKT hk).2
  have hKμ : #K = μ.card := by rw [← hKt]; simp [tp]
  obtain ⟨o, ho⟩ := hI H hHt.ge (Option K) (by
      rw [mk_option, hKμ]; exact add_lt_of_lt hθ0 hμθ (one_lt_aleph0.trans_le hθ0))
    (fun o => o.elim {x | ∀ k ∈ K, G.Adj x k} fun k => Bl G k.1) (by
      intro x hx
      by_cases h : ∀ k ∈ K, G.Adj x k
      · exact mem_iUnion.2 ⟨none, h⟩
      · push Not at h
        obtain ⟨k, hk, hxk⟩ := h
        exact mem_iUnion.2 ⟨some ⟨k, hk⟩, hlt x hx k hk,
          (SimpleGraph.compl_adj _ _ _).2 ⟨(hlt x hx k hk).ne, hxk⟩⟩)
  rcases o with _ | k
  · exact hr ((Has.of_le subset_rfl (hHc.subset inter_subset_left) ho).glue hKc hKt
      fun x hx k hk => ⟨hlt x hx.1 k hk, hx.2 k hk⟩)
  · exact hred k.1 (hKT k.2).1 (Has.of_le (inter_subset_inter_left _ hHE)
      (hHc.subset inter_subset_left) ho)

end Regular

end ExtensionTheorem

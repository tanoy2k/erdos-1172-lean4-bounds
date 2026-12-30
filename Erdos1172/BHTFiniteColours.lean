import Erdos1172.BHTBaseRelation

/-! # Finitely many forbidden colours (Erdős #1172, thread B, iteration 9)

For `κ = q⁺ = 2 ^ q`, `2 ^ κ = κ⁺`, a palette of size at most `q` and a finite set `Bd` of colours
without homogeneous `κ + 2`: all colours of `Bd` are omitted on one set of type `κ ^ (ω + 2)`.
The relation is known: Baumgartner–Hajnal–Todorčević 1993 (BHT), Theorem 4.1, for all finite `k`.
Here BHT's colour sequences `σ` and ultrafilter are combined with the convergent trees of
`BHTTreeCalculus` (idea: appendix of D. Seijo's `PROOF.md`), so no forcing is needed. -/

open Cardinal Ordinal Set Order
universe u
set_option linter.unusedSectionVars false
namespace BHTTree
open OrdinalPartition

section Calc
variable {V K C : Type u} [LinearOrder V] [LinearOrder K] {col : V → V → C} {g : Grade}
  {B : V → V → Prop} {idx : Tree V K → V}

/-- The tops of the children converge to the top in every colour, hereditarily. -/
def CC (col : V → V → C) : Tree V K → Prop
  | .leaf _ => True
  | .node d c => (∀ i, CC col (c i)) ∧ ∀ z < d, ∃ j, ∀ i, j ≤ i → col z (top (c i)) = col z d

theorem CC.thin {η η' : Tree V K} (ht : Thin η' η) (h : CC col η) : CC col η' := by
  induction ht with
  | leaf x => trivial
  | node d c c' φ hφ ht ih =>
    refine ⟨fun i => ih i (h.1 _), fun z hz => (h.2 z hz).imp fun j hj i hi => ?_⟩
    rw [(ht i).top_eq]
    exact hj _ (hi.trans (hφ i))

theorem CC.reflect {η : Tree V K} (h : CC col η) (hη : Good B idx η) {z : V} (hz : z < top η) :
    Sm η {w | ¬ (z < w ∧ col z w = col z (top η))} := by
  induction η with
  | leaf x => exact fun hx => hx ⟨hz, rfl⟩
  | node d c ih =>
    obtain ⟨j, hj⟩ := hη.2.2 z hz
    obtain ⟨j', hj'⟩ := h.2 z hz
    refine ⟨max j j', fun i hi => ?_⟩
    have h1 := ih i (h.1 i) (hη.2.1 i).1 (hj i ((le_max_left _ _).trans hi)).1
    rwa [hj' i ((le_max_right _ _).trans hi)] at h1

theorem L.union {η : Tree V K} {g : Grade} {X Y : Set V} (h : L η g (X ∪ Y)) :
    L η g X ∨ L η g Y := by
  induction η generalizing g with
  | leaf x => cases g with
    | zero => exact h
    | mk f => exact h.elim
  | node d c ih => cases g with
    | zero => exact h.elim
    | mk f =>
      by_contra hcon
      rw [not_or] at hcon
      obtain ⟨h1, h2⟩ := hcon
      simp only [L] at h1 h2
      push Not at h1 h2
      obtain ⟨m, j, h1⟩ := h1
      obtain ⟨m', j', h2⟩ := h2
      obtain ⟨i, hi, n, hn, h3⟩ := h (max m m') (max j j')
      rcases ih i h3 with h4 | h4
      · exact h1 i ((le_max_left _ _).trans hi) n ((le_max_left _ _).trans hn) h4
      · exact h2 i ((le_max_right _ _).trans hi) n ((le_max_right _ _).trans hn) h4

/-- A tower over good trees: `up i a t` says that the towers `t` converge to `a`, and only points
joined to `a` in colour `i` count. -/
inductive Tower (V K C : Type u) : Type u
  | base : Tree V K → Tower V K C
  | up : C → V → (K → Tower V K C) → Tower V K C

def ttop : Tower V K C → V
  | .base η => top η
  | .up _ a _ => a

def SmT : Tower V K C → Set V → Prop
  | .base η, X => Sm η X
  | .up _ _ t, X => ∃ j, ∀ i, j ≤ i → SmT (t i) X

def Pos (col : V → V → C) (g : Grade) : Tower V K C → Set V → Prop
  | .base η, X => L η g X
  | .up i a t, X => ∀ j, ∃ i', j ≤ i' ∧ Pos col g (t i') (X ∩ {y | col y a = i})

/-- `τ` is a good tower with colour sequence `σ` over good trees with tops in `T`. -/
def OK (col : V → V → C) (B : V → V → Prop) (idx : Tree V K → V) (T : Set V) :
    Tower V K C → List C → Prop
  | .base η, σ => σ = [] ∧ Good B idx η ∧ CC col η ∧ top η ∈ T
  | .up i a t, σ => ∃ σ', σ = i :: σ' ∧ (∀ i', OK col B idx T (t i') σ' ∧ ttop (t i') < a) ∧
      ∀ z < a, ∃ j, ∀ i', j ≤ i' → z < ttop (t i') ∧ col z (ttop (t i')) = col z a

theorem Pos.mono {τ : Tower V K C} {X Y : Set V} (h : Pos col g τ X) (hY : X ⊆ Y) :
    Pos col g τ Y := by
  induction τ generalizing X Y with
  | base η => exact L.mono h hY
  | up i a t ih =>
    intro j
    obtain ⟨i', hi, h1⟩ := h j
    exact ⟨i', hi, ih i' h1 (inter_subset_inter_left _ hY)⟩

theorem Pos.diff {τ : Tower V K C} {X Z : Set V} (h : Pos col g τ X) (hZ : SmT τ Z) :
    Pos col g τ (X \ Z) := by
  induction τ generalizing X with
  | base η => exact L.diff h hZ
  | up i a t ih =>
    obtain ⟨j0, hj0⟩ := hZ
    intro j
    obtain ⟨i', hi, h1⟩ := h (max j j0)
    refine ⟨i', (le_max_left _ _).trans hi, (ih i' h1 (hj0 _ ((le_max_right _ _).trans hi))).mono ?_⟩
    rintro x ⟨⟨h2, h3⟩, h4⟩
    exact ⟨⟨h2, h4⟩, h3⟩

theorem Pos.nonempty [Nonempty K] {τ : Tower V K C} {X : Set V} (h : Pos col g τ X) :
    X.Nonempty := by
  induction τ generalizing X with
  | base η => exact L.nonempty h
  | up i a t ih =>
    obtain ⟨i', -, h1⟩ := h (Classical.arbitrary K)
    exact (ih i' h1).mono inter_subset_left

theorem Pos.union {τ : Tower V K C} {X Y : Set V} (h : Pos col g τ (X ∪ Y)) :
    Pos col g τ X ∨ Pos col g τ Y := by
  induction τ generalizing X Y with
  | base η => exact L.union h
  | up i a t ih =>
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    simp only [Pos] at h1 h2
    push Not at h1 h2
    obtain ⟨j, h1⟩ := h1
    obtain ⟨j', h2⟩ := h2
    obtain ⟨i', hi, h3⟩ := h (max j j')
    rw [union_inter_distrib_right] at h3
    rcases ih i' h3 with h4 | h4
    · exact h1 i' ((le_max_left _ _).trans hi) h4
    · exact h2 i' ((le_max_right _ _).trans hi) h4

theorem Pos.fin [Nonempty K] {τ : Tower V K C} (f : V → C) {S : Set C} (hS : S.Finite)
    (h : Pos col g τ {x | f x ∈ S}) : ∃ j ∈ S, Pos col g τ {x | f x = j} := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := h.nonempty
    exact hx.elim
  | @insert a S _ _ ih =>
    rcases Pos.union (X := {x | f x = a}) (Y := {x | f x ∈ S}) (h.mono fun x hx => hx) with h1 | h1
    · exact ⟨a, Or.inl rfl, h1⟩
    · obtain ⟨j, hj, h2⟩ := ih h1
      exact ⟨j, Or.inr hj, h2⟩

theorem SmT.iUnion {k : Cardinal.{u}} (hK : Dir K k) {ι : Type u} (hι : #ι < k)
    {τ : Tower V K C} {X : ι → Set V} (h : ∀ a, SmT τ (X a)) : SmT τ (⋃ a, X a) := by
  induction τ with
  | base η => exact Sm.iUnion hK hι h
  | up i a t ih =>
    obtain ⟨j, hj⟩ := hK.ev hι h
    exact ⟨j, fun i hi => ih i fun a => hj i hi a⟩

theorem SmT.mono {τ : Tower V K C} {X Y : Set V} (h : SmT τ X) (hY : Y ⊆ X) : SmT τ Y := by
  induction τ with
  | base η => exact Sm.mono h hY
  | up i a t ih => exact h.imp fun j hj i hi => ih i (hj i hi)

theorem OK.reflect {T : Set V} {τ : Tower V K C} {σ : List C} (h : OK col B idx T τ σ) {z : V}
    (hz : z < ttop τ) : SmT τ {w | ¬ (z < w ∧ col z w = col z (ttop τ))} := by
  induction τ generalizing σ with
  | base η => exact CC.reflect h.2.2.1 h.2.1 hz
  | up i a t ih =>
    obtain ⟨σ', -, h1, h2⟩ := h
    obtain ⟨j, hj⟩ := h2 z hz
    refine ⟨j, fun i' hi => ?_⟩
    have h3 := ih i' (h1 i').1 (hj i' hi).1
    rwa [(hj i' hi).2] at h3

theorem OK.below [Nonempty K] {T : Set V} {τ : Tower V K C} {σ : List C}
    (h : OK col B idx T τ σ) : SmT τ (Ioi (ttop τ)) := by
  induction τ generalizing σ with
  | base η => exact h.2.1.below
  | up i a t ih =>
    obtain ⟨σ', -, h1, -⟩ := h
    exact ⟨Classical.arbitrary K, fun i _ => (ih i (h1 i).1).mono (Ioi_subset_Ioi (h1 i).2.le)⟩

end Calc

section Stat
variable {V K C : Type u} [LinearOrder V] [WellFoundedLT V] [IsRegularCardinalOrder V]
  [LinearOrder K] [WellFoundedLT K] {k : Cardinal.{u}} {col : V → V → C} {B : V → V → Prop}
  {idx : Tree V K → V} {g : Grade}

/-- Each colour of the sequence of a tower has a homogeneous chain of type `κ` in a positive set. -/
theorem Setup.tower_chain (H : Setup V K k) {T : Set V} {τ : Tower V K C} {σ : List C}
    (h : OK col B idx T τ σ) {X : Set V} (hX : Pos col g τ X) {i : C} (hi : i ∈ σ) :
    ∃ p : K → V, (∀ a, p a ∈ X) ∧ ∀ a b, a < b → p a < p b ∧ col (p a) (p b) = i := by
  have hne := H.ne
  induction τ generalizing σ X with
  | base η => rw [h.1] at hi; simp at hi
  | up i₀ a t ih =>
    obtain ⟨σ', rfl, h1, h2⟩ := h
    by_cases h0 : i ∈ σ'
    · obtain ⟨i', -, h3⟩ := hX (Classical.arbitrary K)
      obtain ⟨p, hp, hp'⟩ := ih i' (h1 i').1 h3 h0
      exact ⟨p, fun a => (hp a).1, hp'⟩
    obtain rfl : i = i₀ := (List.mem_cons.1 hi).resolve_right h0
    obtain ⟨p, hp, hp'⟩ := H.chain (B := fun x y => col x y = i)
      (W := {y | y ∈ X ∧ y < a ∧ col y a = i}) (by
      intro F hF hFk
      obtain ⟨j, hj⟩ := H.dir.ev (ι := F) hFk (P := fun z i' =>
          SmT (t i') {w | ¬ (z.1 < w ∧ col z.1 w = i)}) (by
        rintro ⟨z, hz⟩
        obtain ⟨j, hj⟩ := h2 z (hF hz).2.1
        refine ⟨j, fun i' hi' => ?_⟩
        have h3 := (h1 i').1.reflect (hj i' hi').1
        rwa [(hj i' hi').2, (hF hz).2.2] at h3)
      obtain ⟨i', hi', h4⟩ := hX j
      obtain ⟨x, ⟨⟨hx1, hx2⟩, hx3⟩, hx4⟩ := ((h4.diff (SmT.iUnion H.dir hFk (hj i' hi'))).diff
        (h1 i').1.below).nonempty
      refine ⟨x, ⟨hx1, (not_lt.1 hx4).trans_lt (h1 i').2, hx2⟩, fun z hz => ?_⟩
      by_contra hcon
      exact hx3 (mem_iUnion.2 ⟨⟨z, hz⟩, hcon⟩))
    exact ⟨p, fun a => (hp a).1, hp'⟩

/-- From a tower down to one of its trees. -/
theorem Setup.descend (H : Setup V K k) {T : Set V} {τ : Tower V K C} {σ : List C}
    (h : OK col B idx T τ σ) {Y S : Set V} (hY : Pos col g τ Y) (hS : IsStationary S)
    (Z : V → Set V) (hZ : ∀ b ∈ S, ¬ Pos col g τ (Z b ∩ Y)) :
    ∃ η Y' S', S' ⊆ S ∧ IsStationary S' ∧ Good B idx η ∧ CC col η ∧ top η ∈ T ∧ L η g Y' ∧
      ∀ b ∈ S', ¬ L η g (Z b ∩ Y') := by
  induction τ generalizing σ Y S with
  | base η => exact ⟨η, Y, S, subset_rfl, hS, h.2.1, h.2.2.1, h.2.2.2, hY, hZ⟩
  | up i a t ih =>
    obtain ⟨σ', -, h1, -⟩ := h
    obtain ⟨i', hi'⟩ := H.split hS (ι := K) (by rw [H.hKk]; exact H.hkV) (P := fun i' b =>
        Pos col g (t i') (Y ∩ {y | col y a = i}) ∧
        ¬ Pos col g (t i') (Z b ∩ (Y ∩ {y | col y a = i}))) (by
      intro b hb
      have h8 := hZ b hb
      simp only [Pos] at h8
      push Not at h8
      obtain ⟨j, hj⟩ := h8
      obtain ⟨i', hi, h9⟩ := hY j
      exact ⟨i', h9, by rw [← inter_assoc]; exact hj i' hi⟩)
    obtain ⟨b, hb⟩ := hi'.nonempty
    obtain ⟨η, Y', S', h2, h3⟩ := ih i' (h1 i').1 hb.2.1 hi' fun b hb => hb.2.2
    exact ⟨η, Y', S', h2.trans fun b hb => hb.1, h3⟩

/-- `Reach` together with convergence in all colours. -/
def ReachC (k : Cardinal.{u}) (col : V → V → C) (B : V → V → Prop) (idx : Tree V K → V)
    (g : Grade) : Prop :=
  ∀ S ⊆ Pt k idx, IsStationary S → ∃ η, Good B idx η ∧ CC col η ∧ L η g univ ∧ top η ∈ S ∧
    IsStationary {b | b ∈ S ∧ Rd B b η}

theorem reachC_zero (H : Setup V K k)
    (hred : ∀ S : Set V, IsStationary S → ∃ x ∈ S, ∃ y ∈ S, x < y ∧ ¬ B x y) :
    ReachC k col B idx .zero := by
  intro S hS hSs
  obtain ⟨η, h1, h2, h3, h4⟩ := reach_zero (idx := idx) H hred S hS hSs
  refine ⟨η, h1, ?_, h2, h3, h4⟩
  cases η with
  | leaf x => trivial
  | node d c => exact h2.elim

/-- `F` is reflected from `d` to the top of `η`. -/
def Refl (col : V → V → C) (B : V → V → Prop) (idx : Tree V K → V) (F : Set V) (η : Tree V K)
    (d : V) : Prop :=
  ∀ l ∈ F, l < top η ∧ col l (top η) = col l d ∧
    ∀ η₀, idx η₀ = l → (Rd B (top η) η₀ ↔ Rd B d η₀)

theorem Setup.childC (H : Setup V K k) (hP : ∀ E : Set V, #E < k → #(E → C) < #V)
    (hidx : Function.Injective idx) {g : Grade}
    (hg : ReachC k col B idx g) {T : Set V} (hT : T ⊆ Pt k idx) :
    ¬ IsStationary {d | d ∈ T ∧ ∃ F ⊆ Iio d, #F < k ∧ ∀ η, Good B idx η → CC col η → L η g univ →
      top η ∈ T → idx η < d → top η < d → Rd B d η → ¬ Refl col B idx F η d} := by
  classical
  intro hS
  set S := {d | d ∈ T ∧ ∃ F ⊆ Iio d, #F < k ∧ ∀ η, Good B idx η → CC col η → L η g univ →
      top η ∈ T → idx η < d → top η < d → Rd B d η → ¬ Refl col B idx F η d} with hSdef
  have h1 : ∀ d, ∃ F : Set V, d ∈ S → F ⊆ Iio d ∧ #F < k ∧ ∀ η, Good B idx η → CC col η →
      L η g univ → top η ∈ T → idx η < d → top η < d → Rd B d η → ¬ Refl col B idx F η d := by
    intro d
    by_cases hd : d ∈ S
    · obtain ⟨F, hF⟩ := hd.2
      exact ⟨F, fun _ => hF⟩
    · exact ⟨∅, fun h => absurd h hd⟩
  choose F hF using h1
  obtain ⟨E, hE⟩ := H.press hS (fun d hd => (hT hd.1).1) F fun d hd => ⟨(hF d hd).1, (hF d hd).2.1⟩
  let G : V → Set V := fun d => {l | l ∈ F d ∧ ∃ η₀, idx η₀ = l ∧ Rd B d η₀}
  obtain ⟨E', hE'⟩ := H.press hE (fun d (hd : d ∈ S ∧ F d = E) => (hT hd.1.1).1) G
    fun d (hd : d ∈ S ∧ F d = E) => ⟨fun l (hl : l ∈ G d) => (hF d hd.1).1 hl.1,
      (mk_le_mk_of_subset fun l (hl : l ∈ G d) => hl.1).trans_lt (hF d hd.1).2.1⟩
  have hEk : #E < k := by
    obtain ⟨d, hd⟩ := hE.nonempty
    exact hd.2 ▸ (hF d hd.1).2.1
  obtain ⟨φ, hφ⟩ := H.split hE' (hP E hEk) (P := fun φ d => ∀ l : E, col l.1 d = φ l)
    fun d _ => ⟨fun l => col l.1 d, fun _ => rfl⟩
  obtain ⟨η, h2, h2', h3, h4, h5⟩ := hg _ (by exact fun d hd => hT hd.1.1.1.1) hφ
  obtain ⟨d, ⟨⟨⟨hd, hc⟩, hr⟩, h6⟩⟩ := (H.large h5 (max (idx η) (top η))).nonempty
  obtain ⟨h4, h4c⟩ := h4
  refine (hF d hd.1.1).2.2 η h2 h2' h3 h4.1.1.1 ((le_max_left _ _).trans_lt h6)
    ((le_max_right _ _).trans_lt h6) hr fun l hl => ?_
  have e1 : F (top η) = F d := h4.1.2.trans hd.1.2.symm
  have e2 : G (top η) = G d := h4.2.trans hd.2.symm
  have hlE : l ∈ E := hd.1.2 ▸ hl
  refine ⟨(hF _ h4.1.1).1 (e1 ▸ hl), (h4c ⟨l, hlE⟩).trans (hc ⟨l, hlE⟩).symm, fun η₀ h7 => ?_⟩
  have e3 : ∀ d', l ∈ F d' → (l ∈ G d' ↔ Rd B d' η₀) := fun d' hl' =>
    ⟨fun h => by
      obtain ⟨-, η₁, h8, h9⟩ := h
      rwa [← hidx (h8.trans h7.symm)], fun h => ⟨hl', η₀, h7, h⟩⟩
  rw [← e3 _ (e1 ▸ hl), ← e3 _ hl, e2]

/-- Step A with convergence in all colours. -/
theorem Setup.stepAC (H : Setup V K k) (hP : ∀ E : Set V, #E < k → #(E → C) < #V)
    (hidx : Function.Injective idx) {f : ℕ → Grade}
    (hf : ∀ n, ReachC k col B idx (f n)) {T : Set V} (hT : T ⊆ Pt k idx) :
    ¬ IsStationary {d | d ∈ T ∧ ¬ ∃ c : K → Tree V K, Good B idx (.node d c) ∧
      CC col (.node d c) ∧ L (.node d c) (.mk f) univ ∧ ∀ i, top (c i) ∈ T} := by
  classical
  intro hS
  obtain ⟨d, hd, hd'⟩ : ∃ d, (d ∈ T ∧ ¬ ∃ c : K → Tree V K, Good B idx (.node d c) ∧
      CC col (.node d c) ∧ L (.node d c) (.mk f) univ ∧ ∀ i, top (c i) ∈ T) ∧
      ∀ n, ∀ F ⊆ Iio d, #F < k → ∃ η, Good B idx η ∧ CC col η ∧ L η (f n) univ ∧ top η ∈ T ∧
      idx η < d ∧ top η < d ∧ Rd B d η ∧ Refl col B idx F η d := by
    by_contra hcon
    obtain ⟨n, hn⟩ := H.split hS (ι := ULift.{u} ℕ) ((mk_le_aleph0).trans_lt (H.hk.trans H.hkV))
      (P := fun n d => ∃ F ⊆ Iio d, #F < k ∧ ∀ η, Good B idx η → CC col η → L η (f n.down) univ →
      top η ∈ T → idx η < d → top η < d → Rd B d η → ¬ Refl col B idx F η d) (by
        intro d hd
        by_contra h
        refine hcon ⟨d, hd, fun n F h1 h2 => ?_⟩
        by_contra h3
        exact h ⟨⟨n⟩, F, h1, h2, fun η a1 a2 a3 a4 a5 a6 a7 a8 =>
          h3 ⟨η, a1, a2, a3, a4, a5, a6, a7, a8⟩⟩)
    exact H.childC hP hidx (hf n.down) hT (hn.mono fun d hd => ⟨hd.1.1, hd.2⟩)
  have hne := H.ne
  have h1 : (Iio d).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have h2 := (hT hd.1).1
    have h3 : IsEmpty (Iio d) := by rw [h]; infer_instance
    rw [Order.cof_eq_zero] at h2
    exact (aleph0_pos.trans H.hk).ne h2
  have := h1.to_subtype
  obtain ⟨r, hr⟩ : ∃ r : K → Iio d, Function.Surjective r := by
    have h2 := H.hI d
    rw [← H.hKk] at h2
    obtain ⟨e⟩ := h2
    exact ⟨Function.invFun e, Function.invFun_surjective e.injective⟩
  obtain ⟨s, hs⟩ := cofinal_surj H.hk.le H.hKk H.hKi (T := ULift.{u} ℕ) (mk_le_aleph0.trans H.hk.le)
  choose c a1 a1' a2 a3 a4 a5 a6 a7 using fun i : K => hd' (s i).down
    ((fun j => (r j).1) '' Iio i)
    (by rintro _ ⟨j, -, rfl⟩; exact (r j).2) (mk_image_le.trans_lt (H.hKi i))
  have hev : ∀ l < d, ∃ j, ∀ i, j ≤ i → l < top (c i) ∧ col l (top (c i)) = col l d ∧
      ∀ η₀, idx η₀ = l → (Rd B (top (c i)) η₀ ↔ Rd B d η₀) := by
    intro l hl
    obtain ⟨j, hj⟩ := hr ⟨l, hl⟩
    obtain ⟨j', hj'⟩ : ∃ j', j < j' := by
      by_contra hcon
      push Not at hcon
      have h3 : (univ : Set K) ⊆ insert j (Iio j) := fun x _ => (hcon x).eq_or_lt.imp id id
      have h4 := (mk_le_mk_of_subset h3).trans mk_insert_le
      rw [mk_univ, H.hKk] at h4
      exact absurd (add_lt_of_lt H.hk.le (H.hKi j) (one_lt_aleph0.trans H.hk)) (not_lt.2 h4)
    exact ⟨j', fun i hi => a7 i l ⟨j, hj'.trans_le hi, congrArg Subtype.val hj⟩⟩
  refine hd.2 ⟨c, ⟨(hT hd.1).2, fun i => ⟨a1 i, a5 i, c i, Thin.refl _, a4 i, a6 i⟩,
    fun l hl => (hev l hl).imp fun j hj i hi => ⟨(hj i hi).1, (hj i hi).2.2⟩⟩,
    ⟨a1', fun l hl => (hev l hl).imp fun j hj i hi => (hj i hi).2.1⟩, ?_, a3⟩
  intro m j
  obtain ⟨i, hi, h2⟩ := hs ⟨m⟩ j
  exact ⟨i, hi, m, le_rfl, by simpa [h2] using a2 i⟩

/-- `Setup.thin`, recording that the new tree is a thinning. -/
theorem Setup.thinC (H : Setup V K k) {f : ℕ → Grade} (hf : ∀ n, Const (f n)) {η : Tree V K}
    (hη : Good B idx η) {Y : Set V} (hY : L η (.mk f) Y) {T : Set V} (hT : IsStationary T)
    (h : ∀ b ∈ T, ¬ L η (.mk f) ({x | B x b} ∩ Y)) :
    ∃ η', Thin η' η ∧ Good B idx η' ∧ L η' (.mk f) univ ∧ IsStationary {b | b ∈ T ∧ Rd B b η'} := by
  cases η with
  | leaf x => exact hY.elim
  | node d c =>
    have h1 : #(ULift.{u} ℕ × K) < #V := by
      rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, H.hKk]
      exact mul_lt_of_lt (H.hk.trans H.hkV).le (mk_le_aleph0.trans_lt (H.hk.trans H.hkV)) H.hkV
    obtain ⟨⟨m, j⟩, h2⟩ := H.split hT h1 (P := fun a b => ∀ i, a.2 ≤ i → ∀ n, a.1.down ≤ n →
        ¬ L (c i) (f n) ({x | B x b} ∩ Y)) (by
      intro b hb
      by_contra hcon
      push Not at hcon
      exact h b hb fun m j => by simpa using hcon (⟨m⟩, j))
    obtain ⟨s, hs⟩ := cofinal_surj H.hk.le H.hKk H.hKi (T := ULift.{u} ℕ)
      (mk_le_aleph0.trans H.hk.le)
    obtain ⟨η', h3, h4, h5, h6⟩ := prune_node hf hη hY m.down j ⟨fun i => (s i).down, fun n j => by
      obtain ⟨i, hi, h⟩ := hs ⟨n⟩ j
      exact ⟨i, hi, congrArg ULift.down h⟩⟩
    exact ⟨η', h3, h4, h5, h2.mono fun b hb => ⟨hb.1, h6 _ hb.2⟩⟩

/-- **Matching the pair colour.** If the colours of `Bd` outside `σ` are negligible on the tower for
all `b ∈ S`, some positive set is almost free of `Bd` for stationarily many `b`: otherwise an
ultrafilter of positive sets gives stationarily many `b` one common colour `i ∈ σ`, and an `i`-edge
between two of them ends a homogeneous `κ + 2`. -/
theorem Setup.match_colour (H : Setup V K k) {Bd : Set C} (hCV : #C < #V)
    (hedge : ∀ i ∈ Bd, ∀ S : Set V, IsStationary S → ∃ x ∈ S, ∃ y ∈ S, x < y ∧ col x y = i)
    (hno : ∀ i ∈ Bd, ¬ ∃ (p : K → V) (b b' : V), (∀ i₁ i₂, i₁ < i₂ → p i₁ < p i₂ ∧
      col (p i₁) (p i₂) = i) ∧ (∀ j, p j < b ∧ col (p j) b = i ∧ col (p j) b' = i) ∧ b < b' ∧
      col b b' = i)
    {T S : Set V} {τ : Tower V K C} {σ : List C} (hσ : ∀ i ∈ σ, i ∈ Bd)
    (hτ : OK col B idx T τ σ) (hpos : Pos col g τ univ) (hS : IsStationary S)
    (hcof : ∀ b ∈ S, Order.cof (Iio b) = k ∧ ttop τ < b)
    (hout : ∀ b ∈ S, ¬ Pos col g τ {x | col x b ∈ Bd ∧ col x b ∉ σ}) :
    ∃ Y, Pos col g τ Y ∧ ∃ S' ⊆ S, IsStationary S' ∧
      ∀ b ∈ S', ¬ Pos col g τ ({x | col x b ∈ Bd} ∩ Y) := by
  classical
  by_contra hcon
  push Not at hcon
  have hne := H.ne
  let X : Set V → Set V := fun y => {x | ∀ b ∈ y, col x b ∈ σ}
  -- pressing down finite sets
  have h1 : ¬ IsStationary {b | b ∈ S ∧ ∃ y ⊆ Iio b, y.Finite ∧ Pos col g τ (X y) ∧
      ¬ Pos col g τ (X (insert b y))} := by
    intro hD
    set D := {b | b ∈ S ∧ ∃ y ⊆ Iio b, y.Finite ∧ Pos col g τ (X y) ∧
      ¬ Pos col g τ (X (insert b y))}
    have h2 : ∀ b, ∃ y : Set V, b ∈ D → y ⊆ Iio b ∧ y.Finite ∧ Pos col g τ (X y) ∧
        ¬ Pos col g τ (X (insert b y)) := fun b => by
      by_cases hb : b ∈ D
      · obtain ⟨y, hy⟩ := hb.2
        exact ⟨y, fun _ => hy⟩
      · exact ⟨∅, fun h => absurd h hb⟩
    choose y hy using h2
    obtain ⟨E, hE⟩ := H.press hD (fun d hd => (hcof d hd.1).1) y fun d hd =>
      ⟨(hy d hd).1, (hy d hd).2.1.mk_lt_aleph0.trans H.hk⟩
    obtain ⟨b₀, hb₀⟩ := hE.nonempty
    obtain ⟨b, hb, h3⟩ := hcon (X E) (hb₀.2 ▸ (hy b₀ hb₀.1).2.2.1) _
      (by exact fun b hb => hb.1.1) hE
    have h4 : Pos col g τ ({x | col x b ∈ Bd ∧ col x b ∉ σ} ∪ X (insert b E)) := by
      refine h3.mono fun x hx => ?_
      by_cases h5 : col x b ∈ σ
      · refine Or.inr fun b' hb' => ?_
        rcases hb' with rfl | hb'
        · exact h5
        · exact hx.2 b' hb'
      · exact Or.inl ⟨hx.1, h5⟩
    rcases h4.union with h5 | h5
    · exact hout b hb.1.1 h5
    · exact (hy b hb.1).2.2.2 (by rw [hb.2]; exact h5)
  set F := {b | b ∈ S ∧ ¬ ∃ y ⊆ Iio b, y.Finite ∧ Pos col g τ (X y) ∧
      ¬ Pos col g τ (X (insert b y))} with hFdef
  have hFs : IsStationary F := by
    by_contra h
    refine (isStationary_union_iff H.cofV).not.2 (not_or.2 ⟨h1, h⟩) (hS.mono fun b hb => ?_)
    by_cases h2 : ∃ y ⊆ Iio b, y.Finite ∧ Pos col g τ (X y) ∧ ¬ Pos col g τ (X (insert b y))
    · exact Or.inl ⟨hb, h2⟩
    · exact Or.inr ⟨hb, h2⟩
  have hfip : ∀ y : Finset V, (y : Set V) ⊆ F → Pos col g τ (X y) := by
    intro y
    induction y using Finset.induction_on_max with
    | empty => intro _; exact hpos.mono fun x _ b hb => by simp at hb
    | insert a s ha ih =>
      intro hs
      rw [Finset.coe_insert] at hs ⊢
      by_contra h2
      exact (hs (Or.inl rfl)).2 ⟨s, fun x hx => ha x hx, s.finite_toSet,
        ih fun x hx => hs (Or.inr hx), h2⟩
  -- an ultrafilter of positive sets containing all `X {b}`, `b ∈ F`
  let 𝓖 : Filter V :=
    { sets := {Y | ∃ y : Finset V, (y : Set V) ⊆ F ∧ ¬ Pos col g τ (X y \ Y)}
      univ_sets := ⟨∅, by simp, fun h => by
        obtain ⟨x, hx⟩ := h.nonempty
        exact hx.2 trivial⟩
      sets_of_superset := by
        rintro Y Y' ⟨y, h2, h3⟩ hY
        exact ⟨y, h2, fun h => h3 (h.mono (sdiff_subset_sdiff_right hY))⟩
      inter_sets := by
        rintro Y Y' ⟨y, h2, h3⟩ ⟨y', h2', h3'⟩
        refine ⟨y ∪ y', by rw [Finset.coe_union]; exact union_subset h2 h2', fun h => ?_⟩
        have h4 : Pos col g τ ((X y \ Y) ∪ (X y' \ Y')) := h.mono fun x hx => by
          have h5 : x ∈ X y := fun b hb => hx.1 b (by simp [Finset.mem_coe.1 hb])
          have h6 : x ∈ X y' := fun b hb => hx.1 b (by simp [Finset.mem_coe.1 hb])
          by_cases h7 : x ∈ Y
          · exact Or.inr ⟨h6, fun h8 => hx.2 ⟨h7, h8⟩⟩
          · exact Or.inl ⟨h5, h7⟩
        exact h4.union.elim h3 h3' }
  have hNe : 𝓖.NeBot := ⟨fun h => by
    have h2 : (∅ : Set V) ∈ 𝓖 := by rw [h]; trivial
    obtain ⟨y, h3, h4⟩ := h2
    exact h4 (by rw [sdiff_empty]; exact hfip y h3)⟩
  let U := Ultrafilter.of 𝓖
  have hU : ∀ Y ∈ U, Pos col g τ Y := by
    intro Y hY
    by_contra h
    have h2 : Yᶜ ∈ 𝓖 := ⟨∅, by simp, fun h3 => h (h3.mono fun x hx => by
      by_contra h4; exact hx.2 h4)⟩
    exact Ultrafilter.compl_notMem_iff.2 hY (Ultrafilter.of_le 𝓖 h2)
  have hcolour : ∀ b ∈ F, ∃ i, i ∈ σ ∧ {x | col x b = i} ∈ U := by
    intro b hb
    have h2 : {x | col x b ∈ σ} ∈ U := Ultrafilter.of_le 𝓖 ⟨{b}, by simpa using hb, fun h => by
      obtain ⟨x, hx⟩ := h.nonempty
      exact hx.2 (hx.1 b (by simp))⟩
    have h3 : (⋃ i ∈ {i | i ∈ σ}, {x | col x b = i}) ∈ U := by
      refine Filter.mem_of_superset h2 fun x hx => ?_
      exact mem_iUnion₂.2 ⟨_, hx, rfl⟩
    obtain ⟨i, hi, h4⟩ := (Ultrafilter.finite_biUnion_mem_iff σ.finite_toSet).1 h3
    exact ⟨i, hi, h4⟩
  obtain ⟨i, hi⟩ := H.split hFs hCV hcolour
  obtain ⟨b₀, hb₀⟩ := hi.nonempty
  have hiσ := hb₀.2.1
  obtain ⟨b, hb, b', hb', hbb, hc⟩ := hedge i (hσ i hiσ) _ hi
  have h2 := hU _ (Filter.inter_mem hb.2.2 hb'.2.2)
  obtain ⟨p, hp, hp'⟩ := H.tower_chain hτ (h2.diff hτ.below) hiσ
  exact hno i (hσ i hiσ) ⟨p, b, b', hp', fun j => ⟨(not_lt.1 (hp j).2).trans_lt
    (hcof b hb.1.1).2, (hp j).1.1, (hp j).1.2⟩, hbb, hc⟩

/-- **Step B for finitely many colours.** -/
theorem Setup.stepBC (H : Setup V K k) (hP : ∀ E : Set V, #E < k → #(E → C) < #V)
    (hidx : Function.Injective idx) {Bd : Set C} (hBd : Bd.Finite) (hCV : #C < #V)
    (hred : ∀ S : Set V, IsStationary S → ∃ x ∈ S, ∃ y ∈ S, x < y ∧ col x y ∉ Bd)
    (hedge : ∀ i ∈ Bd, ∀ S : Set V, IsStationary S → ∃ x ∈ S, ∃ y ∈ S, x < y ∧ col x y = i)
    (hno : ∀ i ∈ Bd, ¬ ∃ (p : K → V) (b b' : V), (∀ i₁ i₂, i₁ < i₂ → p i₁ < p i₂ ∧
      col (p i₁) (p i₂) = i) ∧ (∀ j, p j < b ∧ col (p j) b = i ∧ col (p j) b' = i) ∧ b < b' ∧
      col b b' = i)
    {f : ℕ → Grade} (hc : ∀ n, Const (f n))
    (hf : ∀ n, ReachC k col (fun x y => col x y ∈ Bd) idx (f n)) :
    ReachC k col (fun x y => col x y ∈ Bd) idx (.mk f) := by
  classical
  intro T hT hTs
  have hne := H.ne
  let Has : List C → Set V := fun σ => {d | d ∈ T ∧ ∃ τ : Tower V K C,
    OK col (fun x y => col x y ∈ Bd) idx T τ σ ∧ ttop τ = d ∧ Pos col (.mk f) τ univ}
  -- it suffices to climb from any colour sequence
  suffices key : ∀ (n : ℕ) (σ : List C), (∀ i ∈ σ, i ∈ Bd) → (Bd \ {i | i ∈ σ}).ncard = n →
      IsStationary (Has σ) → ∃ η, Good (fun x y => col x y ∈ Bd) idx η ∧ CC col η ∧
        L η (.mk f) univ ∧ top η ∈ T ∧
        IsStationary {b | b ∈ T ∧ Rd (fun x y => col x y ∈ Bd) b η} by
    refine key _ [] (by simp) rfl ?_
    by_contra hcon
    refine (isStationary_union_iff H.cofV).not.2 (not_or.2 ⟨hcon, H.stepAC hP hidx hf hT⟩)
      (hTs.mono fun d hd => ?_)
    by_cases h : ∃ c : K → Tree V K, Good (fun x y => col x y ∈ Bd) idx (.node d c) ∧
      CC col (.node d c) ∧ L (.node d c) (.mk f) univ ∧ ∀ i, top (c i) ∈ T
    · obtain ⟨c, h1, h2, h3, -⟩ := h
      exact Or.inl ⟨hd, .base (.node d c), ⟨rfl, h1, h2, hd⟩, rfl, h3⟩
    · exact Or.inr ⟨hd, h⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro σ hσ hn hD
  have h0 : ∀ d, ∃ τ : Tower V K C, d ∈ Has σ → OK col (fun x y => col x y ∈ Bd) idx T τ σ ∧
      ttop τ = d ∧ Pos col (.mk f) τ univ := fun d => by
    by_cases hd : d ∈ Has σ
    · obtain ⟨τ, h⟩ := hd.2
      exact ⟨τ, fun _ => h⟩
    · exact ⟨.base (.leaf d), fun h => absurd h hd⟩
  choose τ hτ using h0
  by_cases hcase : ∃ a ∈ Has σ, IsStationary {b | b ∈ Has σ ∧
      ¬ Pos col (.mk f) (τ a) {x | col x b ∈ Bd ∧ col x b ∉ σ}}
  · obtain ⟨a, ha, h1⟩ := hcase
    obtain ⟨h2, h3, h4⟩ := hτ a ha
    obtain ⟨Y, hY, S', hS', hSs, h5⟩ := H.match_colour hCV hedge hno hσ h2 h4 (H.large h1 a)
      (by rintro b ⟨hb, hab⟩; exact ⟨(hT hb.1.1).1, h3.symm ▸ hab⟩) (fun b hb => hb.1.2)
    obtain ⟨η, Y', S, hS, hSs, h6, h7, h8, h9, h10⟩ :=
      H.descend h2 hY hSs (fun b => {x | col x b ∈ Bd}) h5
    obtain ⟨η', a1, a2, a3, a4⟩ := H.thinC hc h6 h9 hSs h10
    exact ⟨η', a2, h7.thin a1, a3, a1.top_eq ▸ h8,
      a4.mono fun b hb => ⟨(hS' (hS hb.1)).1.1.1, hb.2⟩⟩
  -- otherwise the colour sequence can be prolonged
  push Not at hcase
  have h1 := H.diag hD _ hcase
  set T' := {b | b ∈ Has σ ∧ ∀ x ∈ Has σ, x < b →
    ¬ ¬ Pos col (.mk f) (τ x) {y | col y b ∈ Bd ∧ col y b ∉ σ}} with hT'
  have h2 := H.stepAC hP hidx (B := fun x y => col x y ∈ Bd) (col := col) (f := fun _ => .zero)
    (fun _ => reachC_zero H hred) (T := T') (fun d hd => hT hd.1.1)
  have h3 : IsStationary {a | a ∈ T' ∧ ∃ c : K → Tree V K,
      Good (fun x y => col x y ∈ Bd) idx (.node a c) ∧ CC col (.node a c) ∧
      ∀ i, top (c i) ∈ T'} := by
    by_contra hcon
    refine (isStationary_union_iff H.cofV).not.2 (not_or.2 ⟨hcon, h2⟩) (h1.mono fun d hd => ?_)
    by_cases h : ∃ c : K → Tree V K, Good (fun x y => col x y ∈ Bd) idx (.node d c) ∧
      CC col (.node d c) ∧ L (.node d c) (.mk fun _ => .zero) univ ∧ ∀ i, top (c i) ∈ T'
    · obtain ⟨c, a1, a2, -, a3⟩ := h
      exact Or.inl ⟨hd, c, a1, a2, a3⟩
    · exact Or.inr ⟨hd, h⟩
  have hfin : (Bd \ {i | i ∈ σ}).Finite := hBd.subset sdiff_subset
  obtain ⟨j, hj⟩ := H.split h3 hCV (P := fun j a => (j ∈ Bd ∧ j ∉ σ) ∧ a ∈ Has (j :: σ)) (by
    rintro a ⟨ha, c, a1, a2, a3⟩
    have h4 : ∀ i, Pos col (.mk f) (τ (top (c i))) {y | col y a ∈ Bd \ {i | i ∈ σ}} := fun i =>
      not_not.1 (ha.2 _ (a3 i).1 (a1.2.1 i).2.1)
    obtain ⟨j, hj, h5⟩ : ∃ j ∈ Bd \ {i | i ∈ σ}, ∀ i₀, ∃ i, i₀ ≤ i ∧
        Pos col (.mk f) (τ (top (c i))) {y | col y a = j} := by
      by_contra hcon
      push Not at hcon
      obtain ⟨i, hi⟩ := H.dir.ev (ι := ↥(Bd \ {i | i ∈ σ})) (hfin.mk_lt_aleph0.trans H.hk)
        (P := fun j i => ¬ Pos col (.mk f) (τ (top (c i))) {y | col y a = j.1})
        fun j => hcon j.1 j.2
      obtain ⟨j, hj, h6⟩ := Pos.fin (fun y => col y a) hfin (h4 i)
      exact hi i le_rfl ⟨j, hj⟩ h6
    refine ⟨j, hj, ha.1.1, .up j a fun i => τ (top (c i)), ⟨σ, rfl, fun i => ?_, fun z hz => ?_⟩,
      rfl, fun i₀ => ?_⟩
    · obtain ⟨b1, b2, -⟩ := hτ _ (a3 i).1
      exact ⟨b1, by rw [b2]; exact (a1.2.1 i).2.1⟩
    · obtain ⟨j₁, h6⟩ := a1.2.2 z hz
      obtain ⟨j₂, h7⟩ := a2.2 z hz
      refine ⟨max j₁ j₂, fun i hi => ?_⟩
      rw [(hτ _ (a3 i).1).2.1]
      exact ⟨(h6 i ((le_max_left _ _).trans hi)).1, h7 i ((le_max_right _ _).trans hi)⟩
    · obtain ⟨i, hi, h6⟩ := h5 i₀
      exact ⟨i, hi, by rwa [univ_inter]⟩)
  obtain ⟨a, ha⟩ := hj.nonempty
  refine ihn _ ?_ (j :: σ) ?_ rfl (hj.mono fun b hb => hb.2.2)
  · rw [← hn]
    refine Set.ncard_lt_ncard ?_ hfin
    refine (Set.ssubset_iff_of_subset ?_).2 ⟨j, ha.2.1, fun h => h.2 (by simp)⟩
    exact fun i hi => ⟨hi.1, fun h => hi.2 (List.mem_cons_of_mem _ h)⟩
  · intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact ha.2.1.1
    · exact hσ i hi

theorem Setup.redC (H : Setup V K k) (hkr : k.IsRegular) (hK : typeLT K = k.ord)
    (hP : ∀ E : Set V, #E < k → #(E → C) < #V)
    (hidx : Function.Injective idx) {Bd : Set C} (hBd : Bd.Finite) (hCV : #C < #V)
    (hred : ∀ S : Set V, IsStationary S → ∃ x ∈ S, ∃ y ∈ S, x < y ∧ col x y ∉ Bd)
    (hedge : ∀ i ∈ Bd, ∀ S : Set V, IsStationary S → ∃ x ∈ S, ∃ y ∈ S, x < y ∧ col x y = i)
    (hno : ∀ i ∈ Bd, ¬ ∃ (p : K → V) (b b' : V), (∀ i₁ i₂, i₁ < i₂ → p i₁ < p i₂ ∧
      col (p i₁) (p i₂) = i) ∧ (∀ j, p j < b ∧ col (p j) b = i ∧ col (p j) b' = i) ∧ b < b' ∧
      col b b' = i) :
    ∃ X : Set V, k.ord ^ (ω + 2 : Ordinal.{u}) ≤ typeLT X ∧
      ∀ x ∈ X, ∀ y ∈ X, x < y → col x y ∉ Bd := by
  have h1 : ∀ n, ReachC k col (fun x y => col x y ∈ Bd) idx (fin n) := by
    intro n
    induction n with
    | zero => exact reachC_zero H hred
    | succ n ih => exact H.stepBC hP hidx hBd hCV hred hedge hno (fun _ => const_fin n) fun _ => ih
  have h2 := H.stepBC hP hidx hBd hCV hred hedge hno const_fin h1
  have h3 := H.pt hkr hidx
  obtain ⟨d, hd, c, hg, hL⟩ : ∃ d ∈ Pt k idx, ∃ c : K → Tree V K,
      Good (fun x y => col x y ∈ Bd) idx (.node d c) ∧
      L (.node d c) (.mk fun _ => .mk fin) univ := by
    by_contra hcon
    refine H.stepAC hP hidx (f := fun _ => .mk fin) (fun _ => h2) subset_rfl
      (h3.mono fun d hd => ⟨hd, ?_⟩)
    rintro ⟨c, a1, -, a2, -⟩
    exact hcon ⟨d, hd, c, a1, a2⟩
  obtain ⟨X, hX, hX'⟩ := exists_red H.hk H.hKk H.hKi H.dir hg hL
  have hne := H.ne
  refine ⟨X, ?_, hX'⟩
  have h4 := H.type_ge hK hg hX (ty_top (κ := k.ord) ?_)
    (p := top (c (Classical.arbitrary K))) (hg.2.1 _).2.1
  · exact h4.trans (TailCalculus.tp_mono inter_subset_left)
  · exact lt_ord.2 (by simpa using one_lt_aleph0.trans H.hk)

end Stat
end BHTTree

import Erdos1172.ManyTopReflection

/-! # Convergent trees (Erdős #1172, thread B, iteration 8)

Combinatorial calculus for `κ⁺ → (κ ^ (ω + 2), κ + 2)²`. A tree has points of `V` as leaves and
`K`-sequences of trees at its nodes. The argument follows the appendix of D. Seijo's `PROOF.md`
(palmentropyc/erdos-1172 @ 05a5382e), itself in the spirit of Baumgartner–Hajnal–Todorčević 1993,
§4. The definitions (grades, no block order inside a node) and all Lean code are written here. -/

open Cardinal Ordinal Set Order
universe u
set_option linter.unusedSectionVars false
namespace BHTTree

inductive Tree (V K : Type u) : Type u
  | leaf : V → Tree V K
  | node : V → (K → Tree V K) → Tree V K

/-- Shape bookkeeping: a node of grade `mk f` must have, for each `m`, cofinally many children
whose grade is some `f n`, `n ≥ m`. -/
inductive Grade : Type
  | zero : Grade
  | mk : (ℕ → Grade) → Grade

variable {V K : Type u} [LinearOrder V] [LinearOrder K]

def top : Tree V K → V
  | .leaf x => x
  | .node d _ => d

/-- `X` is small on the tree. -/
def Sm : Tree V K → Set V → Prop
  | .leaf x, X => x ∉ X
  | .node _ c, X => ∃ j, ∀ i, j ≤ i → Sm (c i) X

/-- `X` is large on the tree, with respect to a grade. -/
def L : Tree V K → Grade → Set V → Prop
  | .leaf x, .zero, X => x ∈ X
  | .leaf _, .mk _, _ => False
  | .node _ _, .zero, _ => False
  | .node _ c, .mk f, X => ∀ (m : ℕ) (j : K), ∃ i, j ≤ i ∧ ∃ n, m ≤ n ∧ L (c i) (f n) X

inductive Thin : Tree V K → Tree V K → Prop
  | leaf (x : V) : Thin (.leaf x) (.leaf x)
  | node (d : V) (c c' : K → Tree V K) (φ : K → K) (hφ : ∀ i, i ≤ φ i)
      (h : ∀ i, Thin (c' i) (c (φ i))) : Thin (.node d c') (.node d c)

theorem Thin.refl : ∀ η : Tree V K, Thin η η
  | .leaf x => .leaf x
  | .node d c => .node d c c id (fun _ => le_rfl) fun i => Thin.refl (c i)

theorem Thin.trans {η₁ η₂ η₃ : Tree V K} (h : Thin η₁ η₂) (h' : Thin η₂ η₃) : Thin η₁ η₃ := by
  induction h generalizing η₃ with
  | leaf x => exact h'
  | node d c c' φ hφ _ ih =>
    cases h' with
    | node _ c₃ _ ψ hψ h2 =>
      exact .node d c₃ c' (fun i => ψ (φ i)) (fun i => (hφ i).trans (hψ _)) fun i => ih i (h2 _)

theorem Thin.top_eq {η₁ η₂ : Tree V K} (h : Thin η₁ η₂) : top η₁ = top η₂ := by
  cases h <;> rfl

theorem Sm.mono {η : Tree V K} {X Y : Set V} (h : Sm η X) (hY : Y ⊆ X) : Sm η Y := by
  induction η with
  | leaf x => exact fun hx => h (hY hx)
  | node d c ih => exact h.imp fun j hj i hi => ih i (hj i hi)

theorem Thin.sm {η₁ η₂ : Tree V K} (h : Thin η₁ η₂) {X : Set V} (hX : Sm η₂ X) : Sm η₁ X := by
  induction h with
  | leaf x => exact hX
  | node d c c' φ hφ _ ih => exact hX.imp fun j hj i hi => ih i (hj _ (hi.trans (hφ i)))

theorem L.mono {η : Tree V K} {g : Grade} {X Y : Set V} (h : L η g X) (hY : X ⊆ Y) : L η g Y := by
  induction η generalizing g with
  | leaf x => cases g with
    | zero => exact hY h
    | mk f => exact h
  | node d c ih => cases g with
    | zero => exact h
    | mk f =>
      intro m j
      obtain ⟨i, hi, n, hn, h1⟩ := h m j
      exact ⟨i, hi, n, hn, ih i h1⟩

theorem L.diff {η : Tree V K} {g : Grade} {X Z : Set V} (h : L η g X) (hZ : Sm η Z) :
    L η g (X \ Z) := by
  induction η generalizing g with
  | leaf x => cases g with
    | zero => exact ⟨h, hZ⟩
    | mk f => exact h
  | node d c ih => cases g with
    | zero => exact h
    | mk f =>
      obtain ⟨j0, hj0⟩ := hZ
      intro m j
      obtain ⟨i, hi, n, hn, h1⟩ := h m (max j j0)
      exact ⟨i, (le_max_left _ _).trans hi, n, hn, ih i h1 (hj0 i ((le_max_right _ _).trans hi))⟩

theorem L.nonempty [Nonempty K] {η : Tree V K} {g : Grade} {X : Set V} (h : L η g X) :
    X.Nonempty := by
  induction η generalizing g with
  | leaf x => cases g with
    | zero => exact ⟨x, h⟩
    | mk f => exact h.elim
  | node d c ih => cases g with
    | zero => exact h.elim
    | mk f =>
      obtain ⟨i, -, n, -, h1⟩ := h 0 (Classical.arbitrary K)
      exact ih i h1

/-- Any two of the conditions "for all large `i`" can be combined; here fewer than `k` of them. -/
def Dir (K : Type u) [LinearOrder K] (k : Cardinal.{u}) : Prop :=
  ∀ s : Set K, #s < k → ∃ j, ∀ i ∈ s, i ≤ j

theorem Dir.ev {k : Cardinal.{u}} (hK : Dir K k) {ι : Type u} (hι : #ι < k) {P : ι → K → Prop}
    (h : ∀ a, ∃ j, ∀ i, j ≤ i → P a i) : ∃ j, ∀ i, j ≤ i → ∀ a, P a i := by
  choose f hf using h
  obtain ⟨j, hj⟩ := hK (range f) (mk_range_le.trans_lt hι)
  exact ⟨j, fun i hi a => hf a i ((hj _ ⟨a, rfl⟩).trans hi)⟩

theorem Sm.iUnion {k : Cardinal.{u}} (hK : Dir K k) {ι : Type u} (hι : #ι < k) {η : Tree V K}
    {X : ι → Set V} (h : ∀ a, Sm η (X a)) : Sm η (⋃ a, X a) := by
  induction η with
  | leaf x =>
    intro hx
    obtain ⟨a, ha⟩ := mem_iUnion.1 hx
    exact h a ha
  | node d c ih =>
    obtain ⟨j, hj⟩ := hK.ev hι h
    exact ⟨j, fun i hi => ih i fun a => hj i hi a⟩

section Good
variable (B : V → V → Prop) (idx : Tree V K → V)

/-- `b` is red (= not blue) to almost all points of the tree. -/
def Rd (b : V) (η : Tree V K) : Prop := Sm η {x | B x b}

def SR (b : V) (η : Tree V K) : Prop := ∃ η₀, Thin η η₀ ∧ idx η₀ < b ∧ Rd B b η₀

/-- `d` is closed under the indexing of trees. -/
def Cl (d : V) : Prop :=
  (∀ x < d, idx (.leaf x) < d) ∧ ∀ d' c, idx (.node d' c) < d → ∀ i, idx (c i) < d

/-- The tops of `c` converge to `d`: they reflect redness to each earlier tree. -/
def Conv (d : V) (c : K → Tree V K) : Prop :=
  ∀ l < d, ∃ j, ∀ i, j ≤ i → l < top (c i) ∧
    ∀ η₀, idx η₀ = l → (Rd B (top (c i)) η₀ ↔ Rd B d η₀)

def Good : Tree V K → Prop
  | .leaf x => Cl idx x
  | .node d c => Cl idx d ∧ (∀ i, Good (c i) ∧ top (c i) < d ∧ SR B idx d (c i)) ∧ Conv B idx d c

variable {B idx}

theorem Good.cl {η : Tree V K} (h : Good B idx η) : Cl idx (top η) := by
  cases η with
  | leaf x => exact h
  | node d c => exact h.1

theorem SR.thin {b : V} {η η' : Tree V K} (h : SR B idx b η) (ht : Thin η' η) : SR B idx b η' := by
  obtain ⟨η₀, h1, h2⟩ := h
  exact ⟨η₀, ht.trans h1, h2⟩

theorem Good.thin_node {d : V} {c c' : K → Tree V K} (h : Good B idx (.node d c)) {φ : K → K}
    (hφ : ∀ i, i ≤ φ i) (ht : ∀ i, Thin (c' i) (c (φ i))) (hc : ∀ i, Good B idx (c' i)) :
    Good B idx (.node d c') := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun i => ⟨hc i, (ht i).top_eq ▸ (h2 (φ i)).2.1, (h2 (φ i)).2.2.thin (ht i)⟩, ?_⟩
  intro l hl
  obtain ⟨j, hj⟩ := h3 l hl
  refine ⟨j, fun i hi => ?_⟩
  rw [(ht i).top_eq]
  exact hj _ (hi.trans (hφ i))

/-- Blue neighbours of the top are blue neighbours of almost all points. -/
theorem Good.blue {η : Tree V K} (h : Good B idx η) {z : V} (hz : z < top η) (hb : B z (top η)) :
    Sm η {w | ¬ (z < w ∧ B z w)} := by
  induction η with
  | leaf x => exact fun hx => hx ⟨hz, hb⟩
  | node d c ih =>
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨j, hj⟩ := h3 z hz
    obtain ⟨j', hj'⟩ := h3 _ (h1.1 z hz)
    refine ⟨max j j', fun i hi => ih i (h2 i).1 (hj i ((le_max_left _ _).trans hi)).1 ?_⟩
    have h4 := (hj' i ((le_max_right _ _).trans hi)).2 _ rfl
    have h5 : ¬ B z (top (c i)) ↔ ¬ B z d := h4
    exact (not_iff_not.1 h5).2 hb

theorem Good.above {η : Tree V K} (h : Good B idx η) {z : V} (hz : z < top η) :
    Sm η (Iic z) := by
  induction η with
  | leaf x => exact fun hx => (not_lt.2 (mem_Iic.1 hx)) hz
  | node d c ih =>
    obtain ⟨j, hj⟩ := h.2.2 z hz
    exact ⟨j, fun i hi => ih i (h.2.1 i).1 (hj i hi).1⟩

theorem Good.below [Nonempty K] {η : Tree V K} (h : Good B idx η) : Sm η (Ioi (top η)) := by
  induction η with
  | leaf x => exact fun hx => lt_irrefl _ hx
  | node d c ih =>
    exact ⟨Classical.arbitrary K, fun i _ => (ih i (h.2.1 i).1).mono
      (Ioi_subset_Ioi (h.2.1 i).2.1.le)⟩

/-- Hereditarily constant grades: these are the finite heights. -/
inductive Const : Grade → Prop
  | zero : Const .zero
  | mk {g : Grade} (h : Const g) : Const (.mk fun _ => g)

/-- **Pruning.** At a constant grade one thinning serves every set `Z`. -/
theorem prune {g : Grade} (hg : Const g) {η : Tree V K} (h : Good B idx η) {Y : Set V}
    (hY : L η g Y) : ∃ η', Thin η' η ∧ Good B idx η' ∧ L η' g univ ∧
      ∀ Z, ¬ L η g (Z ∩ Y) → Sm η' Z := by
  induction hg generalizing η with
  | zero => cases η with
    | leaf x => exact ⟨.leaf x, .leaf x, h, trivial, fun Z hZ hx => hZ ⟨hx, hY⟩⟩
    | node d c => exact hY.elim
  | @mk g hg ih => cases η with
    | leaf x => exact hY.elim
    | node d c =>
      have h1 : ∀ i, ∃ i', i ≤ i' ∧ L (c i') g Y := fun i => by
        obtain ⟨i', h1, _, _, h2⟩ := hY 0 i
        exact ⟨i', h1, h2⟩
      choose φ hφ hL using h1
      choose c' h1 h2 h3 h4 using fun i => ih (h.2.1 (φ i)).1 (hL i)
      refine ⟨.node d c', .node d c c' φ hφ h1, h.thin_node hφ h1 h2,
        fun m j => ⟨j, le_rfl, m, le_rfl, h3 j⟩, fun Z hZ => ?_⟩
      have h5 : ∃ (m : ℕ) (j : K), ∀ i, j ≤ i → ∀ n, m ≤ n → ¬ L (c i) g (Z ∩ Y) := by
        by_contra hcon
        push Not at hcon
        exact hZ fun m j => hcon m j
      obtain ⟨m, j, h5⟩ := h5
      exact ⟨j, fun i hi => h4 i Z (h5 _ (hi.trans (hφ i)) m le_rfl)⟩

/-- Pruning at a node whose children have finite heights, once the bounds `m, j` are fixed. -/
theorem prune_node {f : ℕ → Grade} (hf : ∀ n, Const (f n)) {d : V} {c : K → Tree V K}
    (h : Good B idx (.node d c)) {Y : Set V} (hY : L (.node d c) (.mk f) Y) (m : ℕ) (j : K)
    (hh : ∃ s : K → ℕ, ∀ (n : ℕ) (j : K), ∃ i, j ≤ i ∧ s i = n) :
    ∃ η', Thin η' (.node d c) ∧ Good B idx η' ∧ L η' (.mk f) univ ∧
      ∀ Z, (∀ i, j ≤ i → ∀ n, m ≤ n → ¬ L (c i) (f n) (Z ∩ Y)) → Sm η' Z := by
  obtain ⟨s, hs⟩ := hh
  choose φ hφ ν hν hL using fun i => hY (max m (s i)) (max i j)
  choose c' h1 h2 h3 h4 using fun i => prune (hf (ν i)) (h.2.1 (φ i)).1 (hL i)
  have hφ' : ∀ i, i ≤ φ i := fun i => (le_max_left _ _).trans (hφ i)
  refine ⟨.node d c', .node d c c' φ hφ' h1, h.thin_node hφ' h1 h2, fun n i0 => ?_, fun Z hZ => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := hs n i0
    exact ⟨i, hi, ν i, (le_max_right _ _).trans (hν i), h3 i⟩
  · exact ⟨j, fun i _ => h4 i Z (hZ _ ((le_max_right _ _).trans (hφ i)) _
      ((le_max_left _ _).trans (hν i)))⟩

end Good

section Fusion

/-- Every task is met cofinally often. -/
theorem cofinal_surj {k : Cardinal.{u}} (hk : ℵ₀ ≤ k) (hKk : #K = k)
    (hKi : ∀ j : K, #(Iio j) < k) {T : Type u} [Nonempty T] (hT : #T ≤ k) :
    ∃ s : K → T, ∀ (t : T) (j : K), ∃ i, j ≤ i ∧ s i = t := by
  have h1 : #(K × T) = #K := by
    rw [← mul_def, hKk]
    exact mul_eq_left hk hT (mk_ne_zero T)
  obtain ⟨e⟩ := Cardinal.eq.1 h1
  refine ⟨fun i => (e.symm i).2, fun t j => ?_⟩
  by_contra hcon
  push Not at hcon
  have h2 : ∀ a : K, e (a, t) < j := fun a => by
    by_contra h
    exact hcon _ (not_lt.1 h) (by simp)
  have h3 : #K ≤ #(Iio j) := mk_le_of_injective (f := fun a => (⟨e (a, t), h2 a⟩ : Iio j))
    fun a b hab => by simpa using hab
  exact absurd (hKi j) (not_lt.2 (hKk ▸ h3))

/-- **Fusion.** Fewer than `k` choices never block a task; so `k` tasks are met at once. -/
theorem fusion [WellFoundedLT K] {k : Cardinal.{u}} (hk : ℵ₀ ≤ k) (hKk : #K = k)
    (hKi : ∀ j : K, #(Iio j) < k) {Q T : Type u} [Nonempty T] (hT : #T ≤ k) (R : Q → Q → Prop)
    (hR : ∀ a b, R a b → R b a) (ok : Q → Prop) (pre : T → Q) (post : T → Set Q) (root : Q)
    (hroot : ok root)
    (h : ∀ (t : T) (A : Set Q), #A < k → pre t ∈ A → (∀ q ∈ A, ok q) → A.Pairwise R →
      ∃ q ∈ post t, ok q ∧ ∀ a ∈ A, q ≠ a → R q a) :
    ∃ A : Set Q, root ∈ A ∧ (∀ q ∈ A, ok q) ∧ A.Pairwise R ∧
      ∀ t, pre t ∈ A → ∃ q ∈ post t, q ∈ A := by
  classical
  obtain ⟨s, hs⟩ := cofinal_surj hk hKk hKi hT
  have hstep : ∀ (t : T) (A : Set Q), ∃ q, (#A < k ∧ pre t ∈ A ∧ (∀ q ∈ A, ok q) ∧ A.Pairwise R →
      q ∈ post t ∧ ok q ∧ ∀ a ∈ A, q ≠ a → R q a) ∧ (pre t ∉ A → q = root) := by
    intro t A
    by_cases hA : #A < k ∧ pre t ∈ A ∧ (∀ q ∈ A, ok q) ∧ A.Pairwise R
    · obtain ⟨q, h1, h2⟩ := h t A hA.1 hA.2.1 hA.2.2.1 hA.2.2.2
      exact ⟨q, fun _ => ⟨h1, h2⟩, fun hn => absurd hA.2.1 hn⟩
    · exact ⟨root, fun hn => absurd hn hA, fun _ => rfl⟩
  choose step hstep using hstep
  let F : K → Q := (wellFounded_lt (α := K)).fix fun i rec =>
    step (s i) (insert root {q | ∃ (j : K) (hj : j < i), rec j hj = q})
  let P : K → Set Q := fun i => insert root (F '' Iio i)
  have hF : ∀ i, F i = step (s i) (P i) := by
    intro i
    have h1 := (wellFounded_lt (α := K)).fix_eq (fun i rec =>
      step (s i) (insert root {q | ∃ (j : K) (hj : j < i), rec j hj = q})) i
    refine h1.trans (congrArg (step (s i)) ?_)
    ext x
    simp only [P, mem_insert_iff, mem_image, mem_Iio, exists_prop, mem_ofPred_eq]
    rfl
  have hsmall : ∀ i, #(P i) < k := fun i =>
    (mk_insert_le).trans_lt (add_lt_of_lt hk (mk_image_le.trans_lt (hKi i))
      (one_lt_aleph0.trans_le hk))
  have key : ∀ i, ok (F i) ∧ ∀ a ∈ P i, F i ≠ a → R (F i) a := by
    intro i
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      have h1 : ∀ q ∈ P i, ok q := by
        rintro q (rfl | ⟨j, hj, rfl⟩)
        · exact hroot
        · exact (ih j hj).1
      have h2 : (P i).Pairwise R := by
        rintro a (rfl | ⟨j, hj, rfl⟩) b (rfl | ⟨j', hj', rfl⟩) hab
        · exact absurd rfl hab
        · exact hR _ _ ((ih j' hj').2 _ (Or.inl rfl) hab.symm)
        · exact (ih j hj).2 _ (Or.inl rfl) hab
        · rcases lt_trichotomy j j' with h3 | rfl | h3
          · exact hR _ _ ((ih j' hj').2 _ (Or.inr ⟨j, h3, rfl⟩) hab.symm)
          · exact absurd rfl hab
          · exact (ih j hj).2 _ (Or.inr ⟨j', h3, rfl⟩) hab
      rw [hF i]
      by_cases hp : pre (s i) ∈ P i
      · exact ((hstep (s i) (P i)).1 ⟨hsmall i, hp, h1, h2⟩).2
      · rw [(hstep (s i) (P i)).2 hp]
        exact ⟨hroot, fun a ha hne => h2 (Or.inl rfl) ha hne⟩
  have hmem : ∀ i, F i ∈ insert root (range F) := fun i => Or.inr ⟨i, rfl⟩
  have hpw : (insert root (range F)).Pairwise R := by
    rintro a (rfl | ⟨j, rfl⟩) b (rfl | ⟨j', rfl⟩) hab
    · exact absurd rfl hab
    · exact hR _ _ ((key j').2 _ (Or.inl rfl) hab.symm)
    · exact (key j).2 _ (Or.inl rfl) hab
    · rcases lt_trichotomy j j' with h3 | rfl | h3
      · exact hR _ _ ((key j').2 _ (Or.inr ⟨j, h3, rfl⟩) hab.symm)
      · exact absurd rfl hab
      · exact (key j).2 _ (Or.inr ⟨j', h3, rfl⟩) hab
  have hok : ∀ q ∈ insert root (range F), ok q := by
    rintro q (rfl | ⟨j, rfl⟩)
    · exact hroot
    · exact (key j).1
  refine ⟨insert root (range F), Or.inl rfl, hok, hpw, fun t ht => ?_⟩
  have h1 : ∃ i, s i = t ∧ pre t ∈ P i := by
    rcases ht with h2 | ⟨j, h2⟩
    · obtain ⟨i, -, hi⟩ := hs t (Classical.choice (mk_ne_zero_iff.1 (by
        rw [hKk]; exact (aleph0_pos.trans_le hk).ne')))
      exact ⟨i, hi, Or.inl h2⟩
    · obtain ⟨j', hj'⟩ : ∃ j', j < j' := by
        by_contra hcon
        push Not at hcon
        have h3 : (univ : Set K) ⊆ insert j (Iio j) := fun x _ =>
          (hcon x).eq_or_lt.imp id id
        have h4 := (mk_le_mk_of_subset h3).trans mk_insert_le
        rw [mk_univ, hKk] at h4
        exact absurd (add_lt_of_lt hk (hKi j) (one_lt_aleph0.trans_le hk)) (not_lt.2 h4)
      obtain ⟨i, hi, hi'⟩ := hs t j'
      exact ⟨i, hi', Or.inr ⟨j, hj'.trans_le hi, h2⟩⟩
  obtain ⟨i, rfl, hi⟩ := h1
  have h2 : ∀ q ∈ P i, q ∈ insert root (range F) := by
    rintro q (rfl | ⟨j, -, rfl⟩)
    · exact Or.inl rfl
    · exact hmem j
  refine ⟨F i, ?_, hmem i⟩
  rw [hF i]
  exact ((hstep (s i) (P i)).1 ⟨hsmall i, hi, fun q hq => hok q (h2 q hq), hpw.mono h2⟩).1

end Fusion

section Extract
variable {B : V → V → Prop} {idx : Tree V K → V}

/-- Two trees whose tops are strongly red to each other in the only possible direction. -/
def Compat (B : V → V → Prop) (idx : Tree V K → V) (u v : Tree V K) : Prop :=
  (top u < top v ∧ SR B idx (top v) u) ∨ (top v < top u ∧ SR B idx (top u) v)

/-- One chosen tree does not exclude all late children of another. -/
theorem compat_child [Nonempty K] {d : V} {c : K → Tree V K} (h : Good B idx (.node d c)) {a : Tree V K}
    (ha : Good B idx a) (hc : a = .node d c ∨ Compat B idx a (.node d c)) :
    ∃ j, ∀ i, j ≤ i → Compat B idx (c i) a := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases hc with rfl | ⟨hlt, η₀, ht, hi, hr⟩ | ⟨hlt, η₀, ht, hi, hr⟩
  · exact ⟨Classical.arbitrary K, fun i _ => Or.inl ⟨(h2 i).2.1, (h2 i).2.2⟩⟩
  · obtain ⟨j, hj⟩ := h3 _ hlt
    obtain ⟨j', hj'⟩ := h3 _ hi
    refine ⟨max j j', fun i hij => Or.inr ⟨(hj i ((le_max_left _ _).trans hij)).1, η₀, ht, ?_⟩⟩
    have h4 := hj' i ((le_max_right _ _).trans hij)
    exact ⟨h4.1, (h4.2 _ rfl).2 hr⟩
  · cases ht with
    | node _ c₀ _ φ hφ ht =>
      obtain ⟨j, hj⟩ := hr
      exact ⟨j, fun i hij => Or.inl ⟨(h2 i).2.1.trans hlt, c₀ (φ i), ht i,
        ha.cl.2 _ _ hi _, hj _ (hij.trans (hφ i))⟩⟩

def walk : Tree V K × Grade → List (K × ℕ) → Tree V K × Grade
  | q, [] => q
  | (.node _ c, .mk f), (i, n) :: l => walk (c i, f n) l
  | q, _ :: _ => q

theorem walk_append (q : Tree V K × Grade) (l l' : List (K × ℕ)) :
    walk q (l ++ l') = walk (walk q l) l' := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨_ | _, _ | _⟩ := q <;> try exact ih _
    all_goals (cases l' <;> rfl)

/-- **Red extraction.** A good tree carries a red set that is still large on it. -/
theorem exists_red [WellFoundedLT K] {k : Cardinal.{u}} (hk : ℵ₀ < k) (hKk : #K = k)
    (hKi : ∀ j : K, #(Iio j) < k) (hK : Dir K k) {N : Tree V K} {g : Grade}
    (hN : Good B idx N) (hL : L N g univ) :
    ∃ X : Set V, L N g X ∧ ∀ x ∈ X, ∀ y ∈ X, x < y → ¬ B x y := by
  classical
  have : Nonempty K := mk_ne_zero_iff.1 (by rw [hKk]; exact (aleph0_pos.trans hk).ne')
  let T := List (K × ℕ) × ℕ × K
  have hT : #T ≤ k := by
    have h1 : #(K × ℕ) = k := by
      rw [mk_prod, Cardinal.lift_uzero, mk_nat, lift_aleph0, hKk]; exact mul_aleph0_eq hk.le
    have : Infinite (K × ℕ) := by rw [infinite_iff, h1]; exact hk.le
    have h2 : #(ℕ × K) = k := by
      rw [mk_prod, mk_nat, lift_aleph0, Cardinal.lift_uzero, hKk]; exact aleph0_mul_eq hk.le
    change #(List (K × ℕ) × (ℕ × K)) ≤ k
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_list_eq_mk, h1, h2, mul_eq_self hk.le]
  obtain ⟨A, hroot, hok, hpw, hA⟩ := fusion hk.le hKk hKi hT
    (Q := Tree V K × Grade) (fun u v => Compat B idx u.1 v.1) (fun _ _ h => Or.symm h)
    (fun q => (Good B idx q.1 ∧ L q.1 q.2 univ) ∧ ∃ l, walk (N, g) l = q)
    (fun t => walk (N, g) t.1)
    (fun t => {q | ∀ d c f, walk (N, g) t.1 = (.node d c, .mk f) →
      ∃ i n, t.2.2 ≤ i ∧ t.2.1 ≤ n ∧ q = (c i, f n)}) (N, g) ⟨⟨hN, hL⟩, [], rfl⟩ (by
    rintro ⟨l, m, j⟩ A hAk hpre hok hpw
    dsimp only at hpre ⊢
    obtain ⟨⟨hg1, hg2⟩, -⟩ := hok _ hpre
    rcases hq : walk (N, g) l with ⟨_ | ⟨d, c⟩, _ | f⟩
    · exact ⟨walk (N, g) l, fun d c f h => by simp at h, hok _ hpre,
        fun a ha hne => hpw hpre ha hne⟩
    · exact ⟨walk (N, g) l, fun d c f h => by simp at h, hok _ hpre,
        fun a ha hne => hpw hpre ha hne⟩
    · exact ⟨walk (N, g) l, fun d c f h => by simp at h, hok _ hpre,
        fun a ha hne => hpw hpre ha hne⟩
    · rw [hq] at hg1 hg2 hpre
      obtain ⟨j₁, hj₁⟩ := hK.ev (ι := A) hAk (P := fun a i => Compat B idx (c i) a.1.1) (by
        rintro ⟨a, ha⟩
        refine compat_child hg1 (hok a ha).1.1 ?_
        by_cases h1 : a = (.node d c, .mk f)
        · exact Or.inl (congrArg Prod.fst h1)
        · exact Or.inr (hpw ha hpre h1))
      obtain ⟨i, hi, n, hn, h1⟩ := hg2 m (max j j₁)
      refine ⟨(c i, f n), ?_, ⟨⟨(hg1.2.1 i).1, h1⟩, l ++ [(i, n)], ?_⟩, fun a ha _ =>
        hj₁ i ((le_max_right _ _).trans hi) ⟨a, ha⟩⟩
      · intro d' c' f' h2
        simp only [Prod.mk.injEq, Tree.node.injEq, Grade.mk.injEq] at h2
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
        exact ⟨i, n, (le_max_left _ _).trans hi, hn, rfl⟩
      · rw [walk_append, hq]; rfl)
  refine ⟨{x | ∃ g', ((.leaf x, g') : Tree V K × Grade) ∈ A}, ?_, ?_⟩
  · have key : ∀ (η : Tree V K) (g' : Grade), (η, g') ∈ A →
        L η g' {x | ∃ g', ((.leaf x, g') : Tree V K × Grade) ∈ A} := by
      intro η
      induction η with
      | leaf x =>
        intro g' h
        cases g' with
        | zero => exact ⟨_, h⟩
        | mk f => exact (hok _ h).1.2
      | node d c ih =>
        intro g' h
        cases g' with
        | zero => exact (hok _ h).1.2
        | mk f =>
          intro m j
          obtain ⟨l, hl⟩ := (hok _ h).2
          obtain ⟨q, hq, hqA⟩ := hA (l, m, j) (by dsimp only; rw [hl]; exact h)
          obtain ⟨i, n, hi, hn, rfl⟩ := hq d c f hl
          exact ⟨i, hi, n, hn, ih i _ hqA⟩
    exact key _ _ hroot
  · rintro x ⟨g₁, h1⟩ y ⟨g₂, h2⟩ hxy
    have h3 := hpw h1 h2 (by simpa using fun h => absurd h hxy.ne)
    rcases h3 with ⟨-, η₀, ht, -, hr⟩ | ⟨h4, -⟩
    · cases ht
      exact hr
    · exact absurd h4 (not_lt.2 hxy.le)

end Extract
end BHTTree

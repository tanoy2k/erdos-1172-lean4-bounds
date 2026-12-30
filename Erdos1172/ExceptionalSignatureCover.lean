import Erdos1172.StationaryWitnessCompression

/-!
# Exception-tolerant signature covers (Erdős #1172, lateral thread, iteration 4)

A. An ideal-valued cover lemma: if two points with the same signature are always related by a small
   exceptional set of the earlier one, the domain is small.
B. Hereditary agreement: almost every point has one colour in which every admissible trace is shared
   by non-negligibly many later neighbours. Cardinal and nonstationary instances.
C. A two-sided version without a fixed bounded domain (Fodor): the *same* colour also has the traces
   reflected cofinally below the point. This yields a full-type head all of whose small parts,
   together with its top, extend to stationarily many later points.
D. For finitely many colours the good colours can be made hereditary; for countably many colours the
   same argument needs lower bounds for countable descending sequences.

E. Two limits of the method: the signature bound is needed, and branches of a binary tree agree on
   all small traces while sharing no full head.

Nothing here proves or refutes `ω₃ → (ω₂ + 2)²_ω`.
-/

open Cardinal Ordinal Set

universe u

namespace SignatureCover

open OrdinalPartition

/-! ## A. The cover lemma -/

/-- `Small` is a downward closed family containing the points and closed under unions of
fewer than `ν` members. -/
structure IsSmallness {α : Type u} (Small : Set α → Prop) (ν : Cardinal.{u}) : Prop where
  mono : ∀ {s t : Set α}, s ⊆ t → Small t → Small s
  single : ∀ a, Small {a}
  iUnion : ∀ {ι : Type u} (A : ι → Set α), #ι < ν → (∀ i, Small (A i)) → Small (⋃ i, A i)

section Core

variable {α Sg ι : Type u} [LinearOrder α] [WellFoundedLT α] {Small : Set α → Prop}
  {ν : Cardinal.{u}}

omit [LinearOrder α] [WellFoundedLT α] in
theorem IsSmallness.option (h : IsSmallness Small ν) (hν : ℵ₀ ≤ ν) (hι : #ι < ν) {A : Set α}
    {E : ι → Set α} (hA : Small A) (hE : ∀ i, Small (E i)) : Small (A ∪ ⋃ i, E i) := by
  refine h.mono ?_ (h.iUnion (fun o : Option ι => o.elim A E) ?_ ?_)
  · rintro x (hx | hx)
    · exact mem_iUnion.2 ⟨none, hx⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨some i, hi⟩
  · rw [mk_option]
    exact add_lt_of_lt hν hι (one_lt_aleph0.trans_le hν)
  · rintro (_ | i)
    · exact hA
    · exact hE i

/-- **Exceptional signature cover.** One representative per signature suffices. -/
theorem small_of_signature_cover (h : IsSmallness Small ν) (hν : ℵ₀ ≤ ν) (hS : #Sg < ν)
    (hι : #ι < ν) {B : Set α} (σ : α → Sg) (E : α → ι → Set α)
    (hE : ∀ y ∈ B, ∀ i, Small (E y i))
    (hσ : ∀ y ∈ B, ∀ z ∈ B, y < z → σ y = σ z → ∃ i, z ∈ E y i) : Small B := by
  refine h.mono (t := ⋃ s, B ∩ σ ⁻¹' {s}) (fun y hy => mem_iUnion.2 ⟨σ y, hy, rfl⟩)
    (h.iUnion _ hS fun s => ?_)
  rcases (B ∩ σ ⁻¹' {s}).eq_empty_or_nonempty with he | hne
  · rw [he]
    refine h.mono (empty_subset _) (h.iUnion (ι := PEmpty) (fun _ => ∅) ?_ (fun i => i.elim))
    simpa using aleph0_pos.trans_le hν
  · obtain ⟨y, ⟨hyB, hys⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := α)) _ hne
    refine h.mono ?_ (h.option hν hι (h.single y) (hE y hyB))
    rintro z ⟨hzB, hzs⟩
    rcases (not_lt.1 (hmin z ⟨hzB, hzs⟩)).eq_or_lt with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (mem_iUnion.2 (hσ y hyB z hzB hlt
        ((mem_singleton_iff.1 hys).trans (mem_singleton_iff.1 hzs).symm)))

end Core

/-- Sets of size less than an infinite `l`, possibly singular; unions of fewer than `cf l`. -/
theorem isSmallness_card {α : Type u} {l : Cardinal.{u}} (hl : ℵ₀ ≤ l) :
    IsSmallness (fun s : Set α => #s < l) l.ord.cof where
  mono h ht := (mk_le_mk_of_subset h).trans_lt ht
  single a := by simpa using one_lt_aleph0.trans_le hl
  iUnion {ι} A hι hA := by
    have h1 : ⨆ i, #(A i) < l := iSup_lt_of_lt_cof_ord hι hA
    have h2 : #ι < l := hι.trans_le (cof_ord_le l)
    exact (mk_iUnion_le _).trans_lt (mul_lt_of_lt hl h2 h1)

section Stat
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] [IsRegularCardinalOrder X]

/-- Nonstationary sets, for `#X` regular uncountable. -/
theorem isSmallness_nonstationary (hX : ℵ₀ < #X) :
    IsSmallness (fun s : Set X => ¬ IsStationary s) #X where
  mono h ht hs := ht (hs.mono h)
  single a hs := by
    have := mk_of_isStationary hs
    rw [mk_singleton] at this
    exact ((one_lt_aleph0.trans hX).trans_le this).false
  iUnion {ι} A hι hA hs := by
    have hc : Order.cof X = #X := Order.cof_eq_cardinalMk
    obtain ⟨i, hi⟩ := (isStationary_iUnion_iff (hc ▸ hX.ne') (by simpa [hc] using hι)).mp hs
    exact hA i hi

theorem not_isStationary_Iic (hX : ℵ₀ < #X) (y : X) : ¬ IsStationary (Iic y) := by
  intro h
  have : NoMaxOrder X := by
    refine ⟨fun a => ?_⟩
    by_contra! hc
    have h1 : Order.cof X ≤ #({a} : Set X) := Order.cof_le fun x => ⟨a, rfl, hc x⟩
    rw [Order.cof_eq_cardinalMk, mk_singleton] at h1
    exact ((one_lt_aleph0.trans hX).trans_le h1).false
  obtain ⟨z, hz⟩ := exists_gt y
  obtain ⟨w, hw, hzw⟩ := h.isCofinal z
  exact (hz.trans_le (hzw.trans hw)).false

end Stat

/-! ## B. Hereditary agreement -/

section Agreement

variable {α C D : Type u} [LinearOrder α] [WellFoundedLT α]

/-- The later `i`-neighbours of `y` in `X` whose `i`-trace contains `F`. -/
def later (c : α → α → C) (H : α → C → Set D) (X : Set α) (y : α) (i : C) (F : Set D) : Set α :=
  {z | z ∈ X ∧ y < z ∧ c y z = i ∧ F ⊆ H z i}

/-- One represented colour in which every admissible trace of `y` is shared by non-small many
later neighbours inside `X`. -/
def Good (Small : Set α → Prop) (c : α → α → C) (H : α → C → Set D) (P : α → Set C)
    (Adm : Set (Set D)) (X : Set α) (y : α) : Prop :=
  ∃ i ∈ P y, ∀ F ∈ Adm, F ⊆ H y i → ¬ Small (later c H X y i F)

/-- **Hereditary compatible agreement.** `X` is arbitrary, so this applies again inside any subset.
Edges whose colour is not represented at the earlier point are charged to one small set. -/
theorem small_bad {Small : Set α → Prop} {ν : Cardinal.{u}} (h : IsSmallness Small ν)
    (hν : ℵ₀ ≤ ν) (hC : #C < ν) (c : α → α → C) (H : α → C → Set D) (P : α → Set C)
    (Adm : Set (Set D)) (hS : #(C → Option Adm) < ν) (X : Set α)
    (hP : ∀ y ∈ X, Small {z | z ∈ X ∧ y < z ∧ c y z ∉ P y}) :
    Small {y | y ∈ X ∧ ¬ Good Small c H P Adm X y} := by
  classical
  have h1 : ∀ y i, ∃ o : Option Adm, (y ∈ X ∧ ¬ Good Small c H P Adm X y) →
      (i ∉ P y → o = none) ∧ (i ∈ P y →
      ∃ F : Adm, o = some F ∧ F.1 ⊆ H y i ∧ Small (later c H X y i F.1)) := by
    intro y i
    by_cases hy : (y ∈ X ∧ ¬ Good Small c H P Adm X y) ∧ i ∈ P y
    swap; · exact ⟨none, fun a => ⟨fun _ => rfl, fun b => absurd ⟨a, b⟩ hy⟩⟩
    have h2 := hy.1.2
    simp only [Good, not_exists, not_and, not_forall, not_not] at h2
    obtain ⟨F, hF, hFH, hs⟩ := h2 i hy.2
    exact ⟨some ⟨F, hF⟩, fun _ => ⟨fun hn => absurd hy.2 hn, fun _ => ⟨⟨F, hF⟩, rfl, hFH, hs⟩⟩⟩
  choose σ hσ using h1
  have he : Small ∅ := h.mono (empty_subset _)
    (h.iUnion (ι := PEmpty) (fun _ => ∅) (by simpa using aleph0_pos.trans_le hν) (fun i => i.elim))
  refine small_of_signature_cover (ι := Option C) h hν hS ?_ σ (fun y o => o.elim
    {z | z ∈ X ∧ y < z ∧ c y z ∉ P y} fun i => {z | i ∈ P y ∧ ∃ F, σ y i = some F ∧
      z ∈ later c H X y i F.1}) ?_ ?_
  · rw [mk_option]
    exact add_lt_of_lt hν hC (one_lt_aleph0.trans_le hν)
  · rintro y hy (_ | i)
    · exact hP y hy.1
    · by_cases hi : i ∈ P y
      · obtain ⟨F, hF, -, hs⟩ := (hσ y i hy).2 hi
        refine h.mono ?_ hs
        rintro z ⟨-, F', hF', hz⟩
        rw [hF, Option.some.injEq] at hF'
        exact hF' ▸ hz
      · exact h.mono (fun z hz => absurd hz.1 hi) he
  · intro y hy z hz hyz heq
    by_cases hi : c y z ∈ P y
    · obtain ⟨F, hF, -, -⟩ := (hσ y _ hy).2 hi
      refine ⟨some (c y z), hi, F, hF, hz.1, hyz, rfl, ?_⟩
      have hσ' := (hσ z (c y z) hz).1
      by_cases hzi : c y z ∈ P z
      · obtain ⟨F', hF', hs, -⟩ := (hσ z _ hz).2 hzi
        rw [← heq, hF, Option.some.injEq] at hF'
        exact hF' ▸ hs
      · rw [← heq, hF] at hσ'
        exact absurd (hσ' hzi) (by simp)
    · exact ⟨none, hz.1, hyz, hi⟩

/-- Cardinal instance: all but fewer than `l` points of `X` have a good colour. For regular `l`
the cofinality is `l` itself. -/
theorem card_bad_lt {l : Cardinal.{u}} (hl : ℵ₀ ≤ l) (hcf : ℵ₀ ≤ l.ord.cof) (hC : #C < l.ord.cof)
    (c : α → α → C) (H : α → C → Set D) (P : α → Set C) (Adm : Set (Set D))
    (hS : #(C → Option Adm) < l.ord.cof) (X : Set α)
    (hP : ∀ y ∈ X, #{z | z ∈ X ∧ y < z ∧ c y z ∉ P y} < l) :
    #{y | y ∈ X ∧ ¬ ∃ i ∈ P y, ∀ F ∈ Adm, F ⊆ H y i → l ≤ #(later c H X y i F)} < l := by
  simpa only [Good, not_lt] using small_bad (isSmallness_card hl) hcf hC c H P Adm hS X hP

/-- Stationary instance. -/
theorem stationary_bad [IsRegularCardinalOrder α] (hα : ℵ₀ < #α) (hC : #C < #α)
    (c : α → α → C) (H : α → C → Set D) (P : α → Set C) (Adm : Set (Set D))
    (hS : #(C → Option Adm) < #α) (X : Set α)
    (hP : ∀ y ∈ X, ¬ IsStationary {z | z ∈ X ∧ y < z ∧ c y z ∉ P y}) :
    ¬ IsStationary {y | y ∈ X ∧ ¬ ∃ i ∈ P y, ∀ F ∈ Adm, F ⊆ H y i →
      IsStationary (later c H X y i F)} := by
  simpa only [Good, not_not] using
    small_bad (isSmallness_nonstationary hα) hα.le hC c H P Adm hS X hP

end Agreement

/-! ## C. Two-sided agreement without a fixed bounded domain -/

section TwoSided

variable {X C : Type u} [LinearOrder X]

/-- Earlier `i`-neighbours. -/
def nb (c : Sym2 X → C) (i : C) (y : X) : Set X := {x | x < y ∧ c s(x, y) = i}

/-- Later `i`-neighbours of `y` in `A` that are also `i`-joined to all of `F`. -/
def ext (c : Sym2 X → C) (A : Set X) (i : C) (y : X) (F : Set X) : Set X :=
  {z | z ∈ A ∧ y < z ∧ c s(y, z) = i ∧ F ⊆ nb c i z}

/-- Every small bounded set `F` of earlier `i`-neighbours of `y` is `i`-joined to `i`-neighbours of
`y` in `A` cofinally often below `y` and stationarily often above `y`. -/
def TwoSided (c : Sym2 X → C) (k : Cardinal.{u}) (A : Set X) (i : C) (y : X) : Prop :=
  ∀ F ⊆ nb c i y, #F < k → (∃ b < y, ∀ x ∈ F, x < b) →
    (∀ b < y, ∃ x ∈ A, b < x ∧ x ∈ nb c i y ∧ F ⊆ nb c i x) ∧ IsStationary (ext c A i y F)

theorem TwoSided.mono {c : Sym2 X → C} {k : Cardinal.{u}} {A B : Set X} {i : C} {y : X}
    (h : TwoSided c k A i y) (hAB : A ⊆ B) : TwoSided c k B i y := by
  intro F h1 h2 h3
  obtain ⟨h4, h5⟩ := h F h1 h2 h3
  refine ⟨fun b hb => ?_, h5.mono fun z hz => ⟨hAB hz.1, hz.2⟩⟩
  obtain ⟨x, hx, h⟩ := h4 b hb
  exact ⟨x, hAB hx, h⟩

variable [WellFoundedLT X] [IsRegularCardinalOrder X]

/-- **Two-sided agreement.** Outside a nonstationary subset of `A` one colour works in both
directions and for all small bounded traces. The traces range over the whole space below the
point; Fodor's lemma supplies the common bound. -/
theorem twoSided_almost_all (hX : ℵ₀ < #X) (hC : 2 ^ #C < #X) {k : Cardinal.{u}} (hk : ℵ₀ ≤ k)
    (hS : ∀ b : X, #(C → {F : Set X // F ⊆ Iio b ∧ #F < k}) < #X) (c : Sym2 X → C) {A : Set X}
    (hA : ∀ y ∈ A, #C < Order.cof (Iio y)) :
    ¬ IsStationary {y | y ∈ A ∧ ¬ ∃ i, TwoSided c k A i y} := by
  classical
  intro hB
  set B := {y | y ∈ A ∧ ¬ ∃ i, TwoSided c k A i y} with hBdef
  -- a failing trace for each colour, with one bound and the side on which it fails
  have h1 : ∀ y i, ∃ (F : Set X) (b : X), y ∈ B → F ⊆ nb c i y ∧ #F < k ∧ b < y ∧
      (∀ x ∈ F, x < b) ∧ ((∀ x ∈ A, b < x → x ∈ nb c i y → ¬ F ⊆ nb c i x) ∨
        ¬ IsStationary (ext c A i y F)) := by
    intro y i
    by_cases hy : y ∈ B
    swap; · exact ⟨∅, y, fun h => absurd h hy⟩
    have h2 : ¬ TwoSided c k A i y := fun h => hy.2 ⟨i, h⟩
    unfold TwoSided at h2
    push Not at h2
    obtain ⟨F, hF, hFk, ⟨b, hb, hFb⟩, h3⟩ := h2
    by_cases h4 : ∀ b < y, ∃ x ∈ A, b < x ∧ x ∈ nb c i y ∧ F ⊆ nb c i x
    · exact ⟨F, b, fun _ => ⟨hF, hFk, hb, hFb, Or.inr (h3 h4)⟩⟩
    · push Not at h4
      obtain ⟨b', hb', h5⟩ := h4
      exact ⟨F, max b b', fun _ => ⟨hF, hFk, max_lt hb hb', fun x hx =>
        (hFb x hx).trans_le (le_max_left _ _), Or.inl fun x hx hbx =>
          h5 x hx ((le_max_right _ _).trans_lt hbx)⟩⟩
  choose F g hF using h1
  have h2 : ∀ y, ∃ b, y ∈ B → b < y ∧ ∀ i, g y i < b := by
    intro y
    by_cases hy : y ∈ B
    swap; · exact ⟨y, fun h => absurd h hy⟩
    obtain ⟨b, hb, h⟩ := exists_common_cut (hA y hy.1) (g y) fun i => (hF y i hy).2.2.1
    exact ⟨b, fun _ => ⟨hb, h⟩⟩
  choose f hf using h2
  obtain ⟨b, hb⟩ := exists_isStationary_preimage_singleton
    (by rw [Order.cof_eq_cardinalMk]; exact hX.ne') hB (fun y hy => (hf y hy).1)
  -- equalize traces and failing sides
  let tr : X → C → {F : Set X // F ⊆ Iio b ∧ #F < k} := fun y i =>
    if h : F y i ⊆ Iio b ∧ #(F y i) < k then ⟨F y i, h⟩
    else ⟨∅, empty_subset _, by simpa using aleph0_pos.trans_le hk⟩
  let dn : X → Set C := fun y => {i | ∀ x ∈ A, g y i < x → x ∈ nb c i y → ¬ F y i ⊆ nb c i x}
  obtain ⟨t, ht⟩ := exists_stationary_fibre hX hb (hS b) tr
  obtain ⟨d, hd⟩ := exists_stationary_fibre hX ht (B := Set C) (by rwa [mk_set]) dn
  set T := B ∩ f ⁻¹' {b} ∩ tr ⁻¹' {t} ∩ dn ⁻¹' {d} with hT
  have hTB : ∀ y ∈ T, y ∈ B ∧ b < y ∧ (∀ i, g y i < b) ∧ (∀ i, F y i = (t i).1) ∧ dn y = d := by
    rintro y ⟨⟨⟨hy, hyb⟩, hyt⟩, hyd⟩
    have hyb : f y = b := hyb
    have hyt : tr y = t := hyt
    obtain ⟨h3, h4⟩ := hf y hy
    rw [hyb] at h3 h4
    refine ⟨hy, h3, h4, fun i => ?_, hyd⟩
    have h5 : F y i ⊆ Iio b ∧ #(F y i) < k :=
      ⟨fun x hx => ((hF y i hy).2.2.2.1 x hx).trans (h4 i), (hF y i hy).2.1⟩
    rw [← hyt]
    simp only [tr, dite_eq_left h5]
  obtain ⟨y, hy⟩ := hd.nonempty
  obtain ⟨hyB, hby, hgy, hty, hdy⟩ := hTB y hy
  have hsm := isSmallness_nonstationary hX
  have hCX : #C < #X := (cantor _).trans hC
  refine hsm.option (A := Iic y) (E := fun i => {z | i ∉ d ∧ z ∈ ext c A i y (F y i)}) hX.le hCX
    (not_isStationary_Iic hX y) (fun i hs => ?_) (hd.mono fun z hz => ?_)
  · have hi : i ∉ dn y := by rw [hdy]; exact hs.nonempty.some_mem.1
    exact ((hF y i hyB).2.2.2.2.resolve_left hi) (hs.mono fun z hz => hz.2)
  · rcases le_or_gt z y with hzy | hyz
    · exact Or.inl hzy
    · obtain ⟨hzB, hbz, hgz, htz, hdz⟩ := hTB z hz
      refine Or.inr (mem_iUnion.2 ⟨c s(y, z), fun hi => ?_, hzB.1, hyz, rfl, ?_⟩)
      · rw [← hdz] at hi
        refine hi y hyB.1 ((hgz _).trans hby) ⟨hyz, rfl⟩ ?_
        rw [htz, ← hty]
        exact (hF y _ hyB).1
      · rw [hty, ← htz]
        exact (hF z _ hzB).1

omit [IsRegularCardinalOrder X] in
/-- **Coherent-to-every-small-part head.** At a point of cofinality `k` a two-sided colour gives a
homogeneous `i`-head of type `k`, inside `A` and joined to `y`, such that every small part of it
together with `y` has stationarily many common later `i`-neighbours in `A`. -/
theorem TwoSided.exists_head {c : Sym2 X → C} {k : Cardinal.{u}} {A : Set X} {i : C}
    {y : X} (h : TwoSided c k A i y) (hy : Order.cof (Iio y) = k) :
    ∃ s ⊆ A, s ⊆ nb c i y ∧ Homogeneous c i s ∧ typeLT s = k.ord ∧
      ∀ F ⊆ s, #F < k → IsStationary (ext c A i y F) := by
  classical
  have hbd : ∀ F ⊆ nb c i y, #F < k → ∃ b < y, ∀ x ∈ F, x < b := by
    intro F hF hFk
    obtain ⟨b, hb, h1⟩ := exists_common_cut (ι := F) (by rwa [hy]) (fun x => x.1)
      (fun x => (hF x.2).1)
    exact ⟨b, hb, fun x hx => h1 ⟨x, hx⟩⟩
  have hstep : ∀ F : Set X, ∃ x, F ⊆ nb c i y → #F < k → x ∈ A ∧ x ∈ nb c i y ∧ F ⊆ nb c i x := by
    intro F
    by_cases hF : F ⊆ nb c i y ∧ #F < k
    · obtain ⟨b, hb, h1⟩ := hbd F hF.1 hF.2
      obtain ⟨x, hx, -, h2⟩ := (h F hF.1 hF.2 ⟨b, hb, h1⟩).1 b hb
      exact ⟨x, fun _ _ => ⟨hx, h2⟩⟩
    · exact ⟨y, fun a b => absurd ⟨a, b⟩ hF⟩
  choose step hstep using hstep
  let f : k.ord.ToType → X := (wellFounded_lt (α := k.ord.ToType)).fix fun a rec =>
    step {x | ∃ (b : k.ord.ToType) (hb : b < a), rec b hb = x}
  have hf : ∀ a, f a = step (f '' Iio a) := by
    intro a
    have h1 := (wellFounded_lt (α := k.ord.ToType)).fix_eq (fun a rec =>
      step {x | ∃ (b : k.ord.ToType) (hb : b < a), rec b hb = x}) a
    refine h1.trans (congrArg step ?_)
    ext x
    simp only [mem_image, mem_Iio, exists_prop]
    rfl
  have hsmall : ∀ a, #(f '' Iio a) < k := fun a =>
    mk_image_le.trans_lt (by simpa using mk_Iio_lt a (by simp))
  have key : ∀ a, f a ∈ A ∧ f a ∈ nb c i y ∧ f '' Iio a ⊆ nb c i (f a) := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      rw [hf a]
      exact hstep _ (by rintro _ ⟨b, hb, rfl⟩; exact (ih b hb).2.1) (hsmall a)
  have hlt : StrictMono f := fun a b hab => ((key b).2.2 ⟨a, hab, rfl⟩).1
  have hsub : range f ⊆ nb c i y := by rintro _ ⟨a, rfl⟩; exact (key a).2.1
  refine ⟨range f, by rintro _ ⟨a, rfl⟩; exact (key a).1, hsub, ?_, ?_, fun F hF hFk =>
    (h F (hF.trans hsub) hFk (hbd F (hF.trans hsub) hFk)).2⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact ((key b).2.2 ⟨a, hab, rfl⟩).2
    · exact absurd rfl hne
    · rw [Sym2.eq_swap]; exact ((key a).2.2 ⟨b, hab, rfl⟩).2
  · exact (type_eq.2 ⟨hlt.orderIso.toRelIsoLT⟩).symm.trans (type_toType k.ord)

/-- The arithmetic of the signature space: `#X = m⁺`, `m ^ q = m`, traces of size at most `q`. -/
theorem signature_lt {m q : Cardinal.{u}} (hq : ℵ₀ ≤ q) (h2 : 2 ≤ m) (hX : #X = Order.succ m) (hm : m ^ q = m)
    (hC : #C ≤ q) (b : X) :
    #(C → {F : Set X // F ⊆ Iio b ∧ #F < Order.succ q}) < #X := by
  have h0 : ℵ₀ ≤ m := hq.trans ((cantor q).le.trans (hm ▸ power_le_power_right h2))
  have h1 : #(Iio b) ≤ m := Order.lt_succ_iff.1 (hX ▸ mk_Iio_lt b ord_cardinalMk)
  rw [← power_def, hX]
  refine Order.lt_succ_iff.2 ?_
  calc _ ≤ (m ^ q) ^ #C := power_le_power_right (by
          simp only [Order.lt_succ_iff]
          exact (mk_bounded_subset_le _ _).trans (power_le_power_right (max_le h1 h0)))
    _ ≤ (m ^ q) ^ q := power_le_power_left (by rw [hm]; exact (aleph0_pos.trans_le h0).ne') hC
    _ = m := by rw [hm, hm]

/-- Combined form: `#X = m⁺`, `m ^ q = m`, at most `q` colours, points of cofinality `q⁺`. -/
theorem robust_heads {m q : Cardinal.{u}} (hq : ℵ₀ ≤ q) (h2 : 2 ≤ m) (hX : #X = Order.succ m)
    (hm : m ^ q = m) (hC : #C ≤ q) (c : Sym2 X → C) {A : Set X}
    (hA : ∀ y ∈ A, Order.cof (Iio y) = Order.succ q) :
    ¬ IsStationary {y | y ∈ A ∧ ¬ ∃ i, TwoSided c (Order.succ q) A i y ∧
      ∃ s ⊆ A, s ⊆ nb c i y ∧ Homogeneous c i s ∧ typeLT s = (Order.succ q).ord ∧
        ∀ F ⊆ s, #F ≤ q → IsStationary (ext c A i y F)} := by
  have hqm : 2 ^ q ≤ m := hm ▸ power_le_power_right h2
  have h0 : ℵ₀ < #X := by
    rw [hX, Order.lt_succ_iff]; exact hq.trans ((cantor q).le.trans hqm)
  refine fun hs => twoSided_almost_all h0 ?_ (hq.trans (Order.le_succ q))
    (signature_lt hq h2 hX hm hC) c (A := A) ?_ (hs.mono ?_)
  · rw [hX, Order.lt_succ_iff]
    exact (power_le_power_left two_ne_zero hC).trans hqm
  · intro y hy
    rw [hA y hy]; exact Order.lt_succ_iff.2 hC
  · rintro y ⟨hy, hn⟩
    refine ⟨hy, fun ⟨i, hi⟩ => hn ⟨i, hi, ?_⟩⟩
    simpa only [Order.lt_succ_iff] using
      hi.exists_head (hA y hy)

/-- The case of the open relation: colourings of `[ω₃]²` with at most `ℵ₁` colours, `2^ℵ₁ = ℵ₂`. -/
theorem omega_three_robust_heads (h : (2 : Cardinal.{u}) ^ ℵ_ (1 : Ordinal.{u}) = ℵ_ 2)
    {C : Type u} (hC : #C ≤ ℵ_ 1) (c : Sym2 (ω_ (3 : Ordinal.{u})).ToType → C)
    {A : Set (ω_ (3 : Ordinal.{u})).ToType} (hA : ∀ y ∈ A, Order.cof (Iio y) = ℵ_ 2) :
    ¬ IsStationary {y | y ∈ A ∧ ¬ ∃ i, ∃ s ⊆ A, s ⊆ nb c i y ∧ Homogeneous c i s ∧
      typeLT s = ω_ 2 ∧ ∀ F ⊆ s, #F ≤ ℵ_ 1 → IsStationary (ext c A i y F)} := by
  have hs : ℵ_ (2 : Ordinal.{u}) = Order.succ (ℵ_ 1) := by
    rw [succ_aleph, one_add_one_eq_two]
  have hs3 : ℵ_ (3 : Ordinal.{u}) = Order.succ (ℵ_ 2) := by
    rw [succ_aleph, two_add_one_eq_three]
  refine fun hB => robust_heads (m := ℵ_ 2) (aleph0_le_aleph 1)
    ((natCast_le_aleph0 (n := 2)).trans (aleph0_le_aleph 2)) (by simp [← hs3])
    (by rw [← h, ← power_mul, mul_eq_self (aleph0_le_aleph 1)]) hC c (fun y hy => hs ▸ hA y hy)
    (hB.mono ?_)
  rintro y ⟨hy, hn⟩
  refine ⟨hy, fun ⟨i, _, s, h1, h2, h3, h4, h5⟩ => hn ⟨i, s, h1, h2, h3, ?_, h5⟩⟩
  rw [h4, ← hs, ord_aleph]

end TwoSided

/-! ## D. Hereditary colours -/

/-- A monotone finite-set-valued invariant stabilizes below some point. -/
theorem exists_stable_finite {P C : Type*} [Preorder P] [Finite C] (I : P → Set C) (p : P)
    (hI : Monotone I) : ∃ q ≤ p, ∀ r ≤ q, I r = I q := by
  obtain ⟨-, ⟨q, hq, rfl⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Set C))
    (I '' Iic p) ⟨_, p, le_rfl, rfl⟩
  exact ⟨q, hq, fun r hr => (hI hr).eq_of_not_lt (hmin _ ⟨r, le_trans hr hq, rfl⟩)⟩

/-- For countably many colours, lower bounds of descending sequences suffice. The nonstationary
ideal does not provide them, which is where the finite argument stops. -/
theorem exists_stable_countable {P C : Type*} [Preorder P] [Countable C] (I : P → Set C) (p : P)
    (hI : Monotone I) (hP : ∀ s : ℕ → P, Antitone s → ∃ q, ∀ n, q ≤ s n) :
    ∃ q ≤ p, ∀ r ≤ q, I r = I q := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat C
  have h1 : ∀ (n : ℕ) (q : P), ∃ r ≤ q, ∀ i, e i = n → (∃ r' ≤ q, i ∉ I r') → i ∉ I r := by
    intro n q
    by_cases h : ∃ i, e i = n ∧ ∃ r' ≤ q, i ∉ I r'
    · obtain ⟨i, hi, r, hr, hir⟩ := h
      exact ⟨r, hr, fun j hj _ => he (hi.trans hj.symm) ▸ hir⟩
    · exact ⟨q, le_rfl, fun i hi hr => absurd ⟨i, hi, hr⟩ h⟩
  choose g hg hgI using h1
  let s : ℕ → P := fun n => Nat.rec p (fun n q => g n q) n
  obtain ⟨q, hq⟩ := hP s (antitone_nat_of_succ_le fun n => hg n (s n))
  refine ⟨q, hq 0, fun r hr => (hI hr).antisymm fun i hi => ?_⟩
  by_contra hir
  exact hgI (e i) (s (e i)) i rfl ⟨r, le_trans hr (hq _), hir⟩ (hI (hq (e i + 1)) hi)

section Hereditary

variable {X C : Type u} [LinearOrder X] [WellFoundedLT X] [IsRegularCardinalOrder X]

/-- **Hereditary palette, finitely many colours.** On some stationary `Y ⊆ A` there is a nonempty
set `P` of colours such that inside *every* stationary `Z ⊆ Y` almost all points are two-sided in
*every* colour of `P`, and in no other colour stationarily often. -/
theorem exists_hereditary_palette [Finite C] (hX : ℵ₀ < #X) {k : Cardinal.{u}} (hk : ℵ₀ ≤ k)
    (hS : ∀ b : X, #(C → {F : Set X // F ⊆ Iio b ∧ #F < k}) < #X) (c : Sym2 X → C) {A : Set X}
    (hA : ∀ y ∈ A, #C < Order.cof (Iio y)) (hAs : IsStationary A) :
    ∃ Y ⊆ A, IsStationary Y ∧ ∃ P : Set C, P.Nonempty ∧ ∀ Z ⊆ Y, IsStationary Z →
      ¬ IsStationary {y | y ∈ Z ∧ ¬ ∀ i ∈ P, TwoSided c k Z i y} ∧
      ∀ i ∉ P, ¬ IsStationary {y | y ∈ Z ∧ TwoSided c k Z i y} := by
  have hfin : #C < ℵ₀ := mk_lt_aleph0 C
  have hC2 : 2 ^ #C < #X := (power_lt_aleph0 (by exact_mod_cast natCast_lt_aleph0 (n := 2))
    hfin).trans hX
  have hsm := isSmallness_nonstationary hX
  let I : {Z : Set X // IsStationary Z} → Set C := fun Z =>
    {i | IsStationary {y | y ∈ Z.1 ∧ TwoSided c k Z.1 i y}}
  have hI : Monotone I := fun Z W h i hi => hi.mono fun y hy => ⟨h hy.1, hy.2.mono h⟩
  obtain ⟨⟨Y, hYs⟩, hYA, hst⟩ := exists_stable_finite I ⟨A, hAs⟩ hI
  have hYA : Y ⊆ A := hYA
  refine ⟨Y, hYA, hYs, I ⟨Y, hYs⟩, ?_, fun Z hZ hZs => ⟨fun hbad => ?_, fun i hi hs => ?_⟩⟩
  · by_contra hne
    refine hsm.option (A := {y | y ∈ Y ∧ ¬ ∃ i, TwoSided c k Y i y})
      (E := fun i => {y | y ∈ Y ∧ TwoSided c k Y i y}) hX.le (hfin.trans hX)
      (twoSided_almost_all hX hC2 hk hS c fun y hy => hA y (hYA hy))
      (fun i hs => hne ⟨i, hs⟩) (hYs.mono fun y hy => ?_)
    by_cases h : ∃ i, TwoSided c k Y i y
    · obtain ⟨i, hi⟩ := h
      exact Or.inr (mem_iUnion.2 ⟨i, hy, hi⟩)
    · exact Or.inl ⟨hy, h⟩
  · refine hsm.iUnion (fun i : C => {y | i ∈ I ⟨Y, hYs⟩ ∧ y ∈ Z ∧ ¬ TwoSided c k Z i y})
      (hfin.trans hX) (fun i hs => ?_) (hbad.mono fun y hy => ?_)
    · have hi := hs.nonempty.some_mem.1
      set W := {y | y ∈ Z ∧ ¬ TwoSided c k Z i y} with hW
      have hWs : IsStationary W := hs.mono fun y hy => hy.2
      have hWZ : W ⊆ Z := fun y hy => hy.1
      have h1 : i ∈ I ⟨W, hWs⟩ := by
        rw [hst ⟨W, hWs⟩ (hWZ.trans hZ)]; exact hi
      obtain ⟨y, hy, hyi⟩ := IsStationary.nonempty h1
      exact hy.2 (hyi.mono hWZ)
    · obtain ⟨hyZ, h⟩ := hy
      push Not at h
      obtain ⟨i, hi, h⟩ := h
      exact mem_iUnion.2 ⟨i, hi, hyZ, h⟩
  · refine hi ?_
    rw [← hst ⟨Z, hZs⟩ hZ]
    exact hs

end Hereditary

/-! ## E. What agreement does not give -/

section Limits

/-- Without a bound on the signature space the cover argument fails: with one colour and traces
`{y}`, no later point ever contains the trace of an earlier one. -/
theorem signature_bound_needed {α : Type u} [LinearOrder α] (y : α) :
    ∃ F ⊆ ({y} : Set α), #F < ℵ₀ ∧
      later (fun _ _ => PUnit.unit) (fun z (_ : PUnit.{u+1}) => ({z} : Set α)) univ y ⟨⟩ F = ∅ := by
  refine ⟨{y}, subset_rfl, by simp, ?_⟩
  ext z
  simp only [later, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨-, h1, -, h2⟩
  exact h1.ne (mem_singleton_iff.1 (h2 rfl))

variable {I : Type u} [LinearOrder I]

/-- The nodes of the binary tree of height `I` on the branch `b`. -/
def branch (b : Set I) : Set (I × Set I) := {p | p.2 = b ∩ Iio p.1}

/-- Different branches share only nodes up to one level. -/
theorem branch_inter_bounded {b b' : Set I} (h : b ≠ b') :
    ∃ a, ∀ p ∈ branch b ∩ branch b', p.1 ≤ a := by
  by_contra! hc
  refine h (Set.ext fun x => ?_)
  obtain ⟨p, ⟨h1, h2⟩, hx⟩ := hc x
  have h3 : b ∩ Iio p.1 = b' ∩ Iio p.1 := (show p.2 = _ from h1).symm.trans h2
  constructor
  · exact fun hb => (h3 ▸ (⟨hb, hx⟩ : x ∈ b ∩ Iio p.1) : x ∈ b' ∩ Iio p.1).1
  · exact fun hb => (h3 ▸ (⟨hb, hx⟩ : x ∈ b' ∩ Iio p.1) : x ∈ b ∩ Iio p.1).1

/-- For `#I` regular, every trace of fewer than `#I` nodes of a branch lies on `2 ^ #I` branches.
With `branch_inter_bounded`: full agreement on small traces, and no common full head. -/
theorem branch_trace_shared (hI : ℵ₀ ≤ #I) (hlt : ∀ a : I, #(Iio a) < #I)
    (hreg : ∀ F : Set I, #F < #I → ∃ a, ∀ x ∈ F, x < a) (b : Set I) {F : Set (I × Set I)}
    (hF : F ⊆ branch b) (hFI : #F < #I) : 2 ^ #I ≤ #{b' : Set I | F ⊆ branch b'} := by
  have : Infinite I := infinite_iff.2 hI
  obtain ⟨a, ha⟩ := hreg (Prod.fst '' F) (mk_image_le.trans_lt hFI)
  rw [← mk_compl_of_infinite (Iio a) (hlt a), ← mk_set]
  refine mk_le_of_injective (f := fun S : Set ↑(Iio a)ᶜ =>
    ⟨b ∩ Iio a ∪ Subtype.val '' S, fun p hp => ?_⟩) fun S T hST => ?_
  · have hpa : p.1 < a := ha _ ⟨p, hp, rfl⟩
    refine (show p.2 = _ from hF hp).trans (Set.ext fun x => ?_)
    constructor
    · exact fun hx => ⟨Or.inl ⟨hx.1, hx.2.trans hpa⟩, hx.2⟩
    · rintro ⟨hx | ⟨x, -, rfl⟩, hxp⟩
      · exact ⟨hx.1, hxp⟩
      · exact absurd (lt_trans hxp hpa) x.2
  · have h1 : b ∩ Iio a ∪ Subtype.val '' S = b ∩ Iio a ∪ Subtype.val '' T := congrArg Subtype.val hST
    ext x
    have h2 := Set.ext_iff.1 h1 x.1
    have h3 : x.1 ∉ b ∩ Iio a := fun h => x.2 h.2
    have h4 : a ≤ x.1 := not_lt.1 x.2
    simpa [mem_union, h3, h4] using h2

end Limits

end SignatureCover

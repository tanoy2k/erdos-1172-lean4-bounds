import Erdos1172.BHTTreeCalculus
import Erdos1172.ExactDeclarationCoverage

/-! # The base relation `ω₂ → (ω₁ ^ (ω + 2), ω₁ + 2)²` under GCH (Erdős #1172, Part 3)

Stationary half of the argument of `BHTTreeCalculus`. The result is known: Baumgartner–Hajnal–
Todorčević 1993, Theorem 4.1 (by forcing, in ZFC-generality `(2^{<κ})⁺`), and earlier public Lean
proofs of Part 3. The ground-model argument is that of the appendix of D. Seijo's `PROOF.md`. -/

open Cardinal Ordinal Set Order
universe u
set_option linter.unusedSectionVars false
set_option linter.style.setOption false
namespace BHTTree
open OrdinalPartition

section Stat
variable {V K : Type u} [LinearOrder V] [WellFoundedLT V] [IsRegularCardinalOrder V]
  [LinearOrder K] [WellFoundedLT K]

/-- The cardinal arithmetic used below: `V` has type `κ⁺`, `K` has type `κ`, `κ ^ {<κ} = κ`. -/
structure Setup (V K : Type u) [LinearOrder V] [LinearOrder K] (k : Cardinal.{u}) : Prop where
  hk : ℵ₀ < k
  hKk : #K = k
  hKi : ∀ j : K, #(Iio j) < k
  dir : Dir K k
  hkV : k < #V
  hS : ∀ b : V, #{F : Set V // F ⊆ Iio b ∧ #F < k} < #V
  hI : ∀ b : V, #(Iio b) ≤ k

variable {k : Cardinal.{u}}

theorem Setup.cofV (H : Setup V K k) : Order.cof V ≠ ℵ₀ := by
  rw [Order.cof_eq_cardinalMk]; exact (H.hk.trans H.hkV).ne'

theorem Setup.ne (H : Setup V K k) : Nonempty K :=
  mk_ne_zero_iff.1 (by rw [H.hKk]; exact (aleph0_pos.trans H.hk).ne')

/-- Split a stationary set into fewer than `#V` parts. -/
theorem Setup.split (H : Setup V K k) {T : Set V} (hT : IsStationary T) {ι : Type u}
    (hι : #ι < #V) {P : ι → V → Prop} (h : ∀ b ∈ T, ∃ a, P a b) :
    ∃ a, IsStationary {b | b ∈ T ∧ P a b} := by
  have h1 : IsStationary (⋃ a, {b | b ∈ T ∧ P a b}) := hT.mono fun b hb => by
    obtain ⟨a, ha⟩ := h b hb
    exact mem_iUnion.2 ⟨a, hb, ha⟩
  exact (isStationary_iUnion_iff H.cofV (by simpa [Order.cof_eq_cardinalMk] using hι)).1 h1

/-- Press down small sets. -/
theorem Setup.press (H : Setup V K k) {S : Set V} (hS : IsStationary S)
    (hc : ∀ d ∈ S, Order.cof (Iio d) = k) (G : V → Set V)
    (hG : ∀ d ∈ S, G d ⊆ Iio d ∧ #(G d) < k) : ∃ E, IsStationary {d | d ∈ S ∧ G d = E} := by
  have h1 : ∀ d, ∃ b, d ∈ S → b < d ∧ G d ⊆ Iio b := by
    intro d
    by_cases hd : d ∈ S
    · obtain ⟨b, hb, h⟩ := exists_common_cut (ι := G d) (y := d)
        (by rw [hc d hd]; exact (hG d hd).2) (fun x => x.1) fun x => (hG d hd).1 x.2
      exact ⟨b, fun _ => ⟨hb, fun x hx => h ⟨x, hx⟩⟩⟩
    · exact ⟨d, fun h => absurd h hd⟩
  choose f hf using h1
  obtain ⟨b, hb⟩ := exists_isStationary_preimage_singleton H.cofV hS fun d hd => (hf d hd).1
  obtain ⟨E, hE⟩ := H.split hb (H.hS b) (P := fun E d => G d = E.1) (by
    rintro d ⟨hd, rfl⟩
    exact ⟨⟨G d, (hf d hd).2, (hG d hd).2⟩, rfl⟩)
  exact ⟨E.1, hE.mono fun d hd => ⟨hd.1.1, hd.2⟩⟩

/-- Diagonal union, over all earlier points. -/
theorem Setup.diag' (H : Setup V K k) {T : Set V} (hT : IsStationary T) (Bad : V → V → Prop)
    (h : ∀ x, ¬ IsStationary {b | b ∈ T ∧ Bad x b}) :
    IsStationary {b | b ∈ T ∧ ∀ x < b, ¬ Bad x b} := by
  classical
  by_contra hcon
  have h1 : IsStationary {b | b ∈ T ∧ ∃ x < b, Bad x b} := by
    by_contra h2
    refine (isStationary_union_iff H.cofV).not.2 (not_or.2 ⟨hcon, h2⟩) (hT.mono fun b hb => ?_)
    by_cases h3 : ∃ x < b, Bad x b
    · exact Or.inr ⟨hb, h3⟩
    · push Not at h3
      exact Or.inl ⟨hb, h3⟩
  have h2 : ∀ b, ∃ x, (b ∈ T ∧ ∃ x < b, Bad x b) → x < b ∧ Bad x b := fun b => by
    by_cases hb : b ∈ T ∧ ∃ x < b, Bad x b
    · obtain ⟨x, hx⟩ := hb.2
      exact ⟨x, fun _ => hx⟩
    · exact ⟨b, fun h => absurd h hb⟩
  choose f hf using h2
  obtain ⟨x, hx⟩ := exists_isStationary_preimage_singleton H.cofV h1 fun b hb => (hf b hb).1
  exact h x (hx.mono fun b ⟨hb, he⟩ => ⟨hb.1, (show f b = x from he) ▸ (hf b hb).2⟩)

theorem Setup.diag (H : Setup V K k) {T : Set V} (hT : IsStationary T) (Bad : V → V → Prop)
    (h : ∀ x ∈ T, ¬ IsStationary {b | b ∈ T ∧ Bad x b}) :
    IsStationary {b | b ∈ T ∧ ∀ x ∈ T, x < b → ¬ Bad x b} :=
  (H.diag' hT (fun x b => x ∈ T ∧ Bad x b) fun x hs => by
    obtain ⟨b, hb⟩ := hs.nonempty
    exact h x hb.2.1 (hs.mono fun b hb => ⟨hb.1, hb.2.2⟩)).mono
    fun b hb => ⟨hb.1, fun x hx hxb hB => hb.2 x hxb ⟨hx, hB⟩⟩

theorem Setup.large (H : Setup V K k) {T : Set V} (hT : IsStationary T) (a : V) :
    IsStationary {b | b ∈ T ∧ a < b} := by
  by_contra hcon
  have h1 : ¬ IsStationary (Iic a) := fun h => by
    have h2 := mk_of_isStationary h
    have h3 : #(Iic a) ≤ k := by
      rw [← insert_Iio]
      exact mk_insert_le.trans (add_le_of_le H.hk.le (H.hI a) (one_lt_aleph0.le.trans H.hk.le))
    exact absurd H.hkV (not_lt.2 (h2.trans h3))
  refine (isStationary_union_iff H.cofV).not.2 (not_or.2 ⟨hcon, h1⟩) (hT.mono fun b hb => ?_)
  rcases lt_or_ge a b with h | h
  · exact Or.inl ⟨hb, h⟩
  · exact Or.inr h

variable {B : V → V → Prop} {idx : Tree V K → V}

/-- The points used: cofinality `κ` and closed under the indexing. -/
def Pt (k : Cardinal.{u}) (idx : Tree V K → V) : Set V := {d | Order.cof (Iio d) = k ∧ Cl idx d}

theorem Setup.pt (H : Setup V K k) (hkr : k.IsRegular) (hidx : Function.Injective idx) :
    IsStationary (Pt k idx) := by
  classical
  have h0 := StationaryPattern.isStationary_cof (V := V) hkr H.hkV
  let Bad : V → V → Prop := fun x d =>
    d ≤ idx (.leaf x) ∨ ∃ d' c i, idx (.node d' c) = x ∧ d ≤ idx (c i)
  -- fewer than `#V` points are bounded
  have hbd : ∀ f : K → V, ∃ b, ∀ i, f i ≤ b := by
    intro f
    by_contra hcon
    push Not at hcon
    have h1 : IsCofinal (range f) := fun b => by
      obtain ⟨i, hi⟩ := hcon b
      exact ⟨_, ⟨i, rfl⟩, hi.le⟩
    have h2 := (Order.cof_le h1).trans mk_range_le
    rw [Order.cof_eq_cardinalMk, H.hKk] at h2
    exact absurd H.hkV (not_lt.2 h2)
  have hns : ∀ e x : V, ¬ IsStationary {b | b ∈ {y : V | Order.cof (Iio y) = k} ∧ b ≤ e} :=
    fun e _ h => by
      obtain ⟨b, hb, hb'⟩ := (H.large h e).nonempty
      exact absurd hb.2 (not_le.2 hb')
  refine (H.diag' h0 Bad fun x hbad => ?_).mono fun d hd => ⟨hd.1, fun x hx => ?_, ?_⟩
  · have h2 : ∃ e, ∀ b, Bad x b → b ≤ e := by
      by_cases hx : ∃ d' c, idx (.node d' c) = x
      · obtain ⟨d', c, hx⟩ := hx
        obtain ⟨e, he⟩ := hbd fun i => idx (c i)
        refine ⟨max e (idx (.leaf x)), ?_⟩
        rintro b (h | ⟨d'', c', i, h, h'⟩)
        · exact h.trans (le_max_right _ _)
        · have h3 := hidx (h.trans hx.symm)
          cases h3
          exact (h'.trans (he i)).trans (le_max_left _ _)
      · refine ⟨idx (.leaf x), ?_⟩
        rintro b (h | ⟨d'', c', i, h, h'⟩)
        · exact h
        · exact absurd ⟨_, _, h⟩ hx
    obtain ⟨e, he⟩ := h2
    obtain ⟨b, hb, hb'⟩ := (H.large hbad e).nonempty
    exact absurd (he b hb.2) (not_le.2 hb')
  · exact not_le.1 fun h => hd.2 x hx (Or.inl h)
  · exact fun d' c h i => not_le.1 fun h' => hd.2 _ h (Or.inr ⟨d', c, i, rfl, h'⟩)

/-- The induction hypothesis for a grade. -/
def Reach (k : Cardinal.{u}) (B : V → V → Prop) (idx : Tree V K → V) (g : Grade) : Prop :=
  ∀ S ⊆ Pt k idx, IsStationary S → ∃ η, Good B idx η ∧ L η g univ ∧ top η ∈ S ∧
    IsStationary {b | b ∈ S ∧ Rd B b η}

theorem reach_zero (H : Setup V K k)
    (hred : ∀ S : Set V, IsStationary S → ∃ x ∈ S, ∃ y ∈ S, x < y ∧ ¬ B x y) :
    Reach k B idx .zero := by
  intro S hS hSs
  have h1 := StationaryPattern.forward_degree H.cofV (X := S) (fun x y => ¬ B x y)
    fun T _ hT => hred T hT
  obtain ⟨x, hx, h2⟩ : ∃ x ∈ S, IsStationary {z | z ∈ S ∧ x < z ∧ ¬ B x z} := by
    by_contra hcon
    push Not at hcon
    exact h1 (hSs.mono fun y hy => ⟨hy, hcon y hy⟩)
  exact ⟨.leaf x, (hS hx).2, trivial, hx, h2.mono fun b hb => ⟨hb.1, hb.2.2⟩⟩

/-- One child: at almost every `d ∈ T`, a tree whose top reflects `d` on any given small set. -/
theorem Setup.child (H : Setup V K k) (hidx : Function.Injective idx) {g : Grade}
    (hg : Reach k B idx g) {T : Set V} (hT : T ⊆ Pt k idx) :
    ¬ IsStationary {d | d ∈ T ∧ ∃ F ⊆ Iio d, #F < k ∧ ∀ η, Good B idx η → L η g univ → top η ∈ T →
      idx η < d → top η < d → Rd B d η →
      ¬ ∀ l ∈ F, l < top η ∧ ∀ η₀, idx η₀ = l → (Rd B (top η) η₀ ↔ Rd B d η₀)} := by
  classical
  intro hS
  set S := {d | d ∈ T ∧ ∃ F ⊆ Iio d, #F < k ∧ ∀ η, Good B idx η → L η g univ → top η ∈ T →
      idx η < d → top η < d → Rd B d η →
      ¬ ∀ l ∈ F, l < top η ∧ ∀ η₀, idx η₀ = l → (Rd B (top η) η₀ ↔ Rd B d η₀)} with hSdef
  have h1 : ∀ d, ∃ F : Set V, d ∈ S → F ⊆ Iio d ∧ #F < k ∧ ∀ η, Good B idx η → L η g univ →
      top η ∈ T → idx η < d → top η < d → Rd B d η →
      ¬ ∀ l ∈ F, l < top η ∧ ∀ η₀, idx η₀ = l → (Rd B (top η) η₀ ↔ Rd B d η₀) := by
    intro d
    by_cases hd : d ∈ S
    · obtain ⟨F, hF⟩ := hd.2
      exact ⟨F, fun _ => hF⟩
    · exact ⟨∅, fun h => absurd h hd⟩
  choose F hF using h1
  obtain ⟨E, hE⟩ := H.press hS (fun d hd => (hT hd.1).1) F fun d hd => ⟨(hF d hd).1, (hF d hd).2.1⟩
  let G : V → Set V := fun d => {l | l ∈ F d ∧ ∃ η₀, idx η₀ = l ∧ Rd B d η₀}
  obtain ⟨E', hE'⟩ := H.press hE (fun d (hd : d ∈ S ∧ F d = E) => (hT hd.1.1).1) G fun d (hd : d ∈ S ∧ F d = E) =>
    ⟨fun l (hl : l ∈ G d) => (hF d hd.1).1 hl.1,
      (mk_le_mk_of_subset fun l (hl : l ∈ G d) => hl.1).trans_lt (hF d hd.1).2.1⟩
  obtain ⟨η, h2, h3, h4, h5⟩ := hg _
    (by exact fun d hd => hT hd.1.1.1) hE'
  obtain ⟨d, ⟨⟨hd, hr⟩, h6⟩⟩ := (H.large h5 (max (idx η) (top η))).nonempty
  refine (hF d hd.1.1).2.2 η h2 h3 h4.1.1.1 ((le_max_left _ _).trans_lt h6)
    ((le_max_right _ _).trans_lt h6) hr fun l hl => ?_
  have e1 : F (top η) = F d := h4.1.2.trans hd.1.2.symm
  have e2 : G (top η) = G d := h4.2.trans hd.2.symm
  refine ⟨(hF _ h4.1.1).1 (e1 ▸ hl), fun η₀ h7 => ?_⟩
  have e3 : ∀ d', l ∈ F d' → (l ∈ G d' ↔ Rd B d' η₀) := fun d' hl' =>
    ⟨fun h => by
      obtain ⟨-, η₁, h8, h9⟩ := h
      rwa [← hidx (h8.trans h7.symm)], fun h => ⟨hl', η₀, h7, h⟩⟩
  rw [← e3 _ (e1 ▸ hl), ← e3 _ hl, e2]

/-- **Step A.** Good trees of grade `mk f` over almost every point. -/
theorem Setup.stepA (H : Setup V K k) (hidx : Function.Injective idx) {f : ℕ → Grade}
    (hf : ∀ n, Reach k B idx (f n)) {T : Set V} (hT : T ⊆ Pt k idx) :
    ¬ IsStationary {d | d ∈ T ∧ ¬ ∃ c : K → Tree V K, Good B idx (.node d c) ∧
      L (.node d c) (.mk f) univ ∧ (∀ i, top (c i) ∈ T) ∧ ∀ i, ∃ n, L (c i) (f n) univ} := by
  classical
  intro hS
  obtain ⟨d, hd, hd'⟩ : ∃ d, (d ∈ T ∧ ¬ ∃ c : K → Tree V K, Good B idx (.node d c) ∧
      L (.node d c) (.mk f) univ ∧ (∀ i, top (c i) ∈ T) ∧ ∀ i, ∃ n, L (c i) (f n) univ) ∧
      ∀ n, ∀ F ⊆ Iio d, #F < k → ∃ η, Good B idx η ∧ L η (f n) univ ∧ top η ∈ T ∧
      idx η < d ∧ top η < d ∧ Rd B d η ∧
      ∀ l ∈ F, l < top η ∧ ∀ η₀, idx η₀ = l → (Rd B (top η) η₀ ↔ Rd B d η₀) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨n, hn⟩ := H.split hS (ι := ULift.{u} ℕ) ((mk_le_aleph0).trans_lt (H.hk.trans H.hkV))
      (P := fun n d => ∃ F ⊆ Iio d, #F < k ∧ ∀ η, Good B idx η → L η (f n.down) univ → top η ∈ T →
      idx η < d → top η < d → Rd B d η →
      ¬ ∀ l ∈ F, l < top η ∧ ∀ η₀, idx η₀ = l → (Rd B (top η) η₀ ↔ Rd B d η₀)) (by
        intro d hd
        obtain ⟨n, F, h1, h2, h3⟩ := hcon d ⟨hd.1, by simpa only [not_exists, not_and, not_forall] using hd.2⟩
        refine ⟨⟨n⟩, F, h1, h2, fun η a1 a2 a3 a4 a5 a6 a7 => ?_⟩
        obtain ⟨l, b1, b2⟩ := h3 η a1 a2 a3 a4 a5 a6
        obtain ⟨η₀, b3, b4⟩ := b2 (a7 l b1).1
        have := (a7 l b1).2 η₀ b3
        tauto)
    exact H.child hidx (hf n.down) hT (hn.mono fun d hd => ⟨hd.1.1, hd.2⟩)
  have hne := H.ne
  -- enumerate `Iio d` along `K`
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
  choose c a1 a2 a3 a4 a5 a6 a7 using fun i : K => hd' (s i).down ((fun j => (r j).1) '' Iio i)
    (by rintro _ ⟨j, -, rfl⟩; exact (r j).2) (mk_image_le.trans_lt (H.hKi i))
  refine hd.2 ⟨c, ⟨(hT hd.1).2, fun i => ⟨a1 i, a5 i, c i, Thin.refl _, a4 i, a6 i⟩, ?_⟩, ?_, a3,
    fun i => ⟨_, a2 i⟩⟩
  · intro l hl
    obtain ⟨j, hj⟩ := hr ⟨l, hl⟩
    obtain ⟨j', hj'⟩ : ∃ j', j < j' := by
      by_contra hcon
      push Not at hcon
      have h3 : (univ : Set K) ⊆ insert j (Iio j) := fun x _ => (hcon x).eq_or_lt.imp id id
      have h4 := (mk_le_mk_of_subset h3).trans mk_insert_le
      rw [mk_univ, H.hKk] at h4
      exact absurd (add_lt_of_lt H.hk.le (H.hKi j) (one_lt_aleph0.trans H.hk)) (not_lt.2 h4)
    exact ⟨j', fun i hi => a7 i l ⟨j, hj'.trans_le hi, congrArg Subtype.val hj⟩⟩
  · intro m j
    obtain ⟨i, hi, h2⟩ := hs ⟨m⟩ j
    exact ⟨i, hi, m, le_rfl, by simpa [h2] using a2 i⟩

/-- A blue chain of type `K` inside a set where small subsets have common blue successors. -/
theorem Setup.chain (H : Setup V K k) {W : Set V}
    (h : ∀ F ⊆ W, #F < k → ∃ x ∈ W, ∀ z ∈ F, z < x ∧ B z x) :
    ∃ p : K → V, (∀ i, p i ∈ W) ∧ ∀ i j, i < j → p i < p j ∧ B (p i) (p j) := by
  classical
  obtain ⟨x0, hx0, -⟩ := h ∅ (empty_subset _) (by simpa using aleph0_pos.trans H.hk)
  have hstep : ∀ F : Set V, ∃ x, F ⊆ W → #F < k → x ∈ W ∧ ∀ z ∈ F, z < x ∧ B z x := by
    intro F
    by_cases hF : F ⊆ W ∧ #F < k
    · obtain ⟨x, hx⟩ := h F hF.1 hF.2
      exact ⟨x, fun _ _ => hx⟩
    · exact ⟨x0, fun a b => absurd ⟨a, b⟩ hF⟩
  choose step hstep using hstep
  let p : K → V := (wellFounded_lt (α := K)).fix fun a rec =>
    step {x | ∃ (b : K) (hb : b < a), rec b hb = x}
  have hp : ∀ a, p a = step (p '' Iio a) := by
    intro a
    refine ((wellFounded_lt (α := K)).fix_eq (fun a rec =>
      step {x | ∃ (b : K) (hb : b < a), rec b hb = x}) a).trans (congrArg step ?_)
    ext x
    simp only [mem_image, mem_Iio, exists_prop]
    rfl
  have key : ∀ a, p a ∈ W ∧ ∀ z ∈ p '' Iio a, z < p a ∧ B z (p a) := by
    intro a
    induction a using WellFoundedLT.induction with
    | _ a ih =>
      rw [hp a]
      refine hstep _ ?_ (mk_image_le.trans_lt (H.hKi a))
      rintro _ ⟨b, hb, rfl⟩
      exact (ih b hb).1
  exact ⟨p, fun i => (key i).1, fun i j hij => (key j).2 _ ⟨i, hij, rfl⟩⟩

/-- Statement (5): thin a tree to a large set avoided by stationarily many blue neighbourhoods. -/
theorem Setup.thin (H : Setup V K k) {f : ℕ → Grade} (hf : ∀ n, Const (f n)) {η : Tree V K}
    (hη : Good B idx η) {Y : Set V} (hY : L η (.mk f) Y) {T : Set V} (hT : IsStationary T)
    (h : ∀ b ∈ T, ¬ L η (.mk f) ({x | B x b} ∩ Y)) :
    ∃ η', Good B idx η' ∧ L η' (.mk f) univ ∧ top η' = top η ∧
      IsStationary {b | b ∈ T ∧ Rd B b η'} := by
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
    exact ⟨η', h4, h5, h3.top_eq, h2.mono fun b hb => ⟨hb.1, h6 _ hb.2⟩⟩

/-- **Step B.** Grades all of whose children have finite height are reached. -/
theorem Setup.stepB (H : Setup V K k) (hidx : Function.Injective idx)
    (hred : ∀ S : Set V, IsStationary S → ∃ x ∈ S, ∃ y ∈ S, x < y ∧ ¬ B x y)
    (hblue : ∀ S : Set V, IsStationary S → ∃ x ∈ S, ∃ y ∈ S, x < y ∧ B x y)
    (hno : ¬ ∃ (p : K → V) (b b' : V), (∀ i j, i < j → p i < p j ∧ B (p i) (p j)) ∧
      (∀ i, p i < b ∧ B (p i) b ∧ B (p i) b') ∧ b < b' ∧ B b b')
    {f : ℕ → Grade} (hc : ∀ n, Const (f n)) (hf : ∀ n, Reach k B idx (f n)) :
    Reach k B idx (.mk f) := by
  classical
  intro T₀ hT₀ hT₀s
  have hne := H.ne
  -- a good tree over every point of `T`
  let T := {d | d ∈ T₀ ∧ ∃ η, Good B idx η ∧ L η (.mk f) univ ∧ top η = d}
  have hTs : IsStationary T := by
    by_contra hcon
    refine (isStationary_union_iff H.cofV).not.2 (not_or.2 ⟨hcon, H.stepA hidx hf hT₀⟩)
      (hT₀s.mono fun d hd => ?_)
    by_cases h : ∃ c : K → Tree V K, Good B idx (.node d c) ∧
      L (.node d c) (.mk f) univ ∧ (∀ i, top (c i) ∈ T₀) ∧ ∀ i, ∃ n, L (c i) (f n) univ
    · obtain ⟨c, h1, h2, -⟩ := h
      exact Or.inl ⟨hd, _, h1, h2, rfl⟩
    · exact Or.inr ⟨hd, h⟩
  have hT : T ⊆ Pt k idx := fun d hd => hT₀ hd.1
  have h0 : ∀ d, ∃ η, d ∈ T → Good B idx η ∧ L η (.mk f) univ ∧ top η = d := fun d => by
    by_cases hd : d ∈ T
    · obtain ⟨η, h⟩ := hd.2
      exact ⟨η, fun _ => h⟩
    · exact ⟨.leaf d, fun h => absurd h hd⟩
  choose N hN using h0
  have finish : ∀ d ∈ T, ∀ Y, L (N d) (.mk f) Y → ∀ S ⊆ T, IsStationary S →
      (∀ b ∈ S, ¬ L (N d) (.mk f) ({x | B x b} ∩ Y)) →
      ∃ η, Good B idx η ∧ L η (.mk f) univ ∧ top η ∈ T₀ ∧
        IsStationary {b | b ∈ T₀ ∧ Rd B b η} := by
    intro d hd Y hY S hS hSs h
    obtain ⟨η, h1, h2, h3, h4⟩ := H.thin hc (hN d hd).1 hY hSs h
    exact ⟨η, h1, h2, by rw [h3, (hN d hd).2.2]; exact hd.1,
      h4.mono fun b hb => ⟨(hS hb.1).1, hb.2⟩⟩
  by_cases hcase : ∃ d ∈ T, IsStationary {b | b ∈ T ∧ ¬ L (N d) (.mk f) {x | B x b}}
  · obtain ⟨d, hd, h1⟩ := hcase
    exact finish d hd univ (hN d hd).2.1 _
      (by exact fun b hb => hb.1) h1 fun b hb => by
      rw [inter_univ]; exact hb.2
  push Not at hcase
  have h1 := H.diag hTs _ hcase
  set T' := {b | b ∈ T ∧ ∀ x ∈ T, x < b → ¬ ¬ L (N x) (.mk f) {y | B y b}} with hT'
  -- `a ∈ T'` is a limit of points `γ i ∈ T'`
  obtain ⟨a, ha, c, h2, h3⟩ : ∃ a ∈ T', ∃ c : K → Tree V K, Good B idx (.node a c) ∧
      ∀ i, top (c i) ∈ T' := by
    by_contra hcon
    push Not at hcon
    refine H.stepA hidx (B := B) (f := fun _ => .zero) (fun _ => reach_zero H hred)
      (T := T') (fun d hd => hT hd.1) (h1.mono fun a ha => ⟨ha, ?_⟩)
    rintro ⟨c, h2, -, h3, -⟩
    obtain ⟨i, hi⟩ := hcon a ha c h2
    exact hi (h3 i)
  let γ : K → V := fun i => top (c i)
  have hγa : ∀ i, γ i < a := fun i => (h2.2.1 i).2.1
  have hγT : ∀ i, γ i ∈ T := fun i => (h3 i).1
  have hLa : ∀ i, L (N (γ i)) (.mk f) {y | B y a} := fun i =>
    not_not.1 (ha.2 _ (hγT i) (hγa i))
  let Pos : Set V → Prop := fun X => ∀ j, ∃ i, j ≤ i ∧ L (N (γ i)) (.mk f) (X ∩ {y | B y a})
  have hPosU : Pos univ := fun j => ⟨j, le_rfl, by rw [univ_inter]; exact hLa j⟩
  -- (6)
  have h6 : ∀ b b', a < b → b < b' → B b b' → ¬ Pos ({y | B y b} ∩ {y | B y b'}) := by
    intro b b' hab hbb hB hpos
    let W := {y | y < a ∧ B y a ∧ B y b ∧ B y b'}
    obtain ⟨p, hp, hp'⟩ := H.chain (B := B) (W := W) (by
      intro F hF hFk
      obtain ⟨j, hj⟩ := H.dir.ev (ι := F) hFk (P := fun z i =>
          Sm (N (γ i)) {w | ¬ (z.1 < w ∧ B z.1 w)}) (by
        rintro ⟨z, hz⟩
        obtain ⟨j, hj⟩ := h2.2.2 z (hF hz).1
        obtain ⟨j', hj'⟩ := h2.2.2 _ (h2.1.1 z (hF hz).1)
        refine ⟨max j j', fun i hi => ?_⟩
        have h4 := (hj' i ((le_max_right _ _).trans hi)).2 _ rfl
        have h5 : ¬ B z (γ i) ↔ ¬ B z a := h4
        have h7 := (hN _ (hγT i))
        refine h7.1.blue ?_ ?_
        · rw [h7.2.2]; exact (hj i ((le_max_left _ _).trans hi)).1
        · rw [h7.2.2]; exact (not_iff_not.1 h5).2 (hF hz).2.1)
      obtain ⟨i, hi, h4⟩ := hpos j
      have h7 := hN _ (hγT i)
      obtain ⟨x, ⟨⟨hx1, hx2⟩, hx3⟩, hx4⟩ := ((h4.diff (Sm.iUnion H.dir hFk (hj i hi))).diff
        h7.1.below).nonempty
      rw [h7.2.2] at hx4
      refine ⟨x, ⟨(not_lt.1 hx4).trans_lt (hγa i), hx2, hx1.1, hx1.2⟩, fun z hz => ?_⟩
      by_contra hcon
      exact hx3 (mem_iUnion.2 ⟨⟨z, hz⟩, hcon⟩))
    exact hno ⟨p, b, b', hp', fun i => ⟨(hp i).1.trans hab, (hp i).2.2.1, (hp i).2.2.2⟩, hbb, hB⟩
  -- (7)
  obtain ⟨X, hX, S, hS, hSs, h7⟩ : ∃ X, Pos X ∧ ∃ S ⊆ T', IsStationary S ∧
      ∀ b ∈ S, ¬ Pos (X ∩ {y | B y b}) := by
    by_cases h8 : IsStationary {b | b ∈ T' ∧ ¬ Pos {y | B y b}}
    · exact ⟨univ, hPosU, _, by exact fun b hb => hb.1, h8, fun b hb => by rw [univ_inter]; exact hb.2⟩
    have hD : IsStationary {b | (b ∈ T' ∧ a < b) ∧ Pos {y | B y b}} := by
      by_contra hcon
      refine (isStationary_union_iff H.cofV).not.2 (not_or.2 ⟨h8, hcon⟩)
        ((H.large h1 a).mono fun b hb => ?_)
      by_cases h9 : Pos {y | B y b}
      · exact Or.inr ⟨hb, h9⟩
      · exact Or.inl ⟨hb.1, h9⟩
    have h9 := StationaryPattern.forward_degree H.cofV (X := {b | (b ∈ T' ∧ a < b) ∧
      Pos {y | B y b}}) (fun x y => B x y) fun T _ hT => hblue T hT
    obtain ⟨b, hb, h10⟩ : ∃ b ∈ {b | (b ∈ T' ∧ a < b) ∧ Pos {y | B y b}}, IsStationary
        {z | z ∈ {b | (b ∈ T' ∧ a < b) ∧ Pos {y | B y b}} ∧ b < z ∧ B b z} := by
      by_contra hcon
      push Not at hcon
      exact h9 (hD.mono fun y hy => ⟨hy, hcon y hy⟩)
    exact ⟨_, hb.2, _, by exact fun b' hb' => hb'.1.1.1, h10, fun b' hb' =>
      h6 b b' hb.1.2 hb'.2.1 hb'.2.2⟩
  obtain ⟨i, hi⟩ := H.split hSs (ι := K) (by rw [H.hKk]; exact H.hkV) (P := fun i b =>
      L (N (γ i)) (.mk f) (X ∩ {y | B y a}) ∧
      ¬ L (N (γ i)) (.mk f) ((X ∩ {y | B y b}) ∩ {y | B y a})) (by
    intro b hb
    have h8 := h7 b hb
    simp only [Pos] at h8
    push Not at h8
    obtain ⟨j, hj⟩ := h8
    obtain ⟨i, hi, h9⟩ := hX j
    exact ⟨i, h9, hj i hi⟩)
  obtain ⟨b, hb⟩ := hi.nonempty
  refine finish (γ i) (hγT i) _ hb.2.1 _ (by exact fun b hb => (hS hb.1).1) hi
    fun b hb h => hb.2.2 ?_
  refine h.mono ?_
  rintro x ⟨h1, h2, h3⟩
  exact ⟨⟨h2, h1⟩, h3⟩

/-! ### Order types -/

open TailCalculus in
theorem one_le_tp {S : Set V} (h : S.Nonempty) : 1 ≤ tp S := by
  have := h.to_subtype
  exact one_le_iff_ne_zero.2 (type_ne_zero_of_nonempty _)

/-- The order type guaranteed by a grade: at a node, `κ` blocks of the limit type `b`. -/
def Ty (κ : Ordinal.{u}) : Grade → Ordinal.{u} → Prop
  | .zero, ρ => ρ = 1
  | .mk f, ρ => ∃ (σ : ℕ → Ordinal.{u}) (b : Ordinal.{u}), (∀ n, Ty κ (f n) (σ n)) ∧
      (∀ τ, (∀ m, ∃ n, m ≤ n ∧ σ n ≤ τ) → b ≤ τ) ∧ ρ = b * κ

theorem mul_le_of_succ {b τ ξ : Ordinal.{u}} (h : ∀ ζ < ξ, b * succ ζ ≤ τ) : b * ξ ≤ τ := by
  by_contra hcon
  rw [not_le] at hcon
  have hb : b ≠ 0 := by rintro rfl; simp at hcon
  have h1 : τ / b < ξ := (lt_mul_iff_div_lt hb).1 hcon
  exact absurd (lt_mul_succ_div τ hb) (not_lt.2 (h _ h1))

open TailCalculus in
theorem Setup.type_ge (H : Setup V K k) (hK : typeLT K = k.ord) {η : Tree V K}
    (hη : Good B idx η) {g : Grade} {X : Set V} (hX : L η g X) {ρ : Ordinal.{u}}
    (hρ : Ty k.ord g ρ) {p : V} (hp : p < top η) : ρ ≤ tp (X ∩ Ioc p (top η)) := by
  induction η generalizing g ρ p with
  | leaf x => cases g with
    | mk f => exact hX.elim
    | zero =>
      rw [show ρ = 1 from hρ]
      exact one_le_tp ⟨x, hX, hp, le_rfl⟩
  | node d c ih => cases g with
    | zero => exact hX.elim
    | mk f =>
      obtain ⟨σ, b, hσ, hb, rfl⟩ := hρ
      obtain ⟨-, h2, h3⟩ := hη
      have hne := H.ne
      have hp : p < d := hp
      have bd : ∀ {ι : Type u}, #ι < k → ∀ e : ι → V, (∀ a, e a < d) →
          ∃ q, p ≤ q ∧ q < d ∧ ∀ a, e a ≤ q := by
        intro ι hι e he
        obtain ⟨j, hj⟩ := H.dir.ev hι (P := fun a i => e a < top (c i)) fun a =>
          (h3 _ (he a)).imp fun j hj i hi => (hj i hi).1
        exact ⟨max p (top (c j)), le_max_left _ _, max_lt hp (h2 j).2.1, fun a =>
          (hj j le_rfl a).le.trans (le_max_right _ _)⟩
      have claim : ∀ i : K, ∃ q, p ≤ q ∧ q < d ∧
          b * succ (typein (α := K) (· < ·) i) ≤ tp (X ∩ Ioc p q) := by
        intro i
        induction i using WellFoundedLT.induction with
        | _ i ihi =>
          choose q hq1 hq2 hq3 using fun a : Iio i => ihi a.1 a.2
          obtain ⟨q₀, h4, h5, h6⟩ := bd (H.hKi i) q hq2
          have h7 : b * typein (α := K) (· < ·) i ≤ tp (X ∩ Ioc p q₀) := by
            refine mul_le_of_succ fun ζ hζ => ?_
            obtain ⟨i', rfl⟩ := mem_range_typein_iff (r := ((· < ·) : K → K → Prop)) |>.2
              (hζ.trans (typein_lt_type (α := K) (· < ·) i))
            have h8 : i' < i := (typein_lt_typein (α := K) (· < ·)).1 hζ
            exact (hq3 ⟨i', h8⟩).trans (tp_mono (inter_subset_inter_right _
              (Ioc_subset_Ioc_right (h6 ⟨i', h8⟩))))
          obtain ⟨j, hj⟩ := h3 q₀ h5
          choose r hr n hn hL using fun m : ULift.{u} ℕ => hX m.down j
          obtain ⟨q₁, h8, h9, h10⟩ := bd (mk_le_aleph0.trans_lt H.hk) (fun m => top (c (r m)))
            fun m => (h2 _).2.1
          have h01 : q₀ ≤ q₁ := (hj _ (hr ⟨0⟩)).1.le.trans (h10 ⟨0⟩)
          refine ⟨q₁, h8, h9, ?_⟩
          have h11 : b ≤ tp (X ∩ Ioc q₀ q₁) := hb _ fun m => ⟨n ⟨m⟩, hn ⟨m⟩,
            (ih (r ⟨m⟩) (h2 _).1 (hL ⟨m⟩) (hσ _) (hj _ (hr ⟨m⟩)).1).trans
              (tp_mono (inter_subset_inter_right _ (Ioc_subset_Ioc_right (h10 ⟨m⟩))))⟩
          rw [mul_succ]
          refine (add_le_add h7 h11).trans ?_
          rw [← tp_union fun x (hx : x ∈ X ∩ Ioc p q₀) y (hy : y ∈ X ∩ Ioc q₀ q₁) =>
            hx.2.2.trans_lt hy.2.1]
          refine tp_mono (union_subset ?_ ?_)
          · exact inter_subset_inter_right _ (Ioc_subset_Ioc_right h01)
          · exact inter_subset_inter_right _ (Ioc_subset_Ioc_left h4)
      rw [← hK]
      refine mul_le_of_succ fun ζ hζ => ?_
      obtain ⟨i, rfl⟩ := mem_range_typein_iff (r := ((· < ·) : K → K → Prop)) |>.2 hζ
      obtain ⟨q, -, h5, h6⟩ := claim i
      exact h6.trans (tp_mono (inter_subset_inter_right _ (Ioc_subset_Ioc_right h5.le)))

/-- Height `n`. -/
def fin : ℕ → Grade
  | 0 => .zero
  | n + 1 => .mk fun _ => fin n

theorem const_fin : ∀ n, Const (fin n)
  | 0 => .zero
  | n + 1 => .mk (const_fin n)

theorem ty_fin (κ : Ordinal.{u}) : ∀ n : ℕ, Ty κ (fin n) (κ ^ (n : Ordinal.{u}))
  | 0 => by simp [fin, Ty]
  | n + 1 => ⟨fun _ => κ ^ (n : Ordinal.{u}), κ ^ (n : Ordinal.{u}), fun _ => ty_fin κ n,
      fun τ h => (h 0).choose_spec.2, by rw [← opow_add_one]; simp⟩

theorem ty_top {κ : Ordinal.{u}} (hκ : 1 < κ) :
    Ty κ (.mk fun _ => .mk fin) (κ ^ (ω + 2 : Ordinal.{u})) := by
  have h1 : Ty κ (.mk fin) (κ ^ (ω + 1 : Ordinal.{u})) := by
    refine ⟨fun n => κ ^ (n : Ordinal.{u}), κ ^ (ω : Ordinal.{u}), ty_fin κ, fun τ h => ?_,
      by rw [← opow_add_one]⟩
    refine (opow_le_of_isSuccLimit (zero_lt_one.trans hκ).ne' isSuccLimit_omega0).2 fun b hb => ?_
    obtain ⟨m, rfl⟩ := lt_omega0.1 hb
    obtain ⟨n, hn, h2⟩ := h m
    exact (opow_le_opow_right (zero_lt_one.trans hκ) (by exact_mod_cast hn)).trans h2
  refine ⟨fun _ => κ ^ (ω + 1 : Ordinal.{u}), _, fun _ => h1, fun τ h => (h 0).choose_spec.2, ?_⟩
  rw [← opow_add_one]
  congr 1
  rw [add_assoc, one_add_one_eq_two]

/-- **Abstract base relation**: no blue `κ + 2`, no large one-coloured stationary set, so there is a
red set of type `κ ^ (ω + 2)`. -/
theorem Setup.red (H : Setup V K k) (hkr : k.IsRegular) (hK : typeLT K = k.ord)
    (hidx : Function.Injective idx)
    (hred : ∀ S : Set V, IsStationary S → ∃ x ∈ S, ∃ y ∈ S, x < y ∧ ¬ B x y)
    (hblue : ∀ S : Set V, IsStationary S → ∃ x ∈ S, ∃ y ∈ S, x < y ∧ B x y)
    (hno : ¬ ∃ (p : K → V) (b b' : V), (∀ i j, i < j → p i < p j ∧ B (p i) (p j)) ∧
      (∀ i, p i < b ∧ B (p i) b ∧ B (p i) b') ∧ b < b' ∧ B b b') :
    ∃ X : Set V, k.ord ^ (ω + 2 : Ordinal.{u}) ≤ typeLT X ∧
      ∀ x ∈ X, ∀ y ∈ X, x < y → ¬ B x y := by
  have h1 : ∀ n, Reach k B idx (fin n) := by
    intro n
    induction n with
    | zero => exact reach_zero H hred
    | succ n ih => exact H.stepB hidx hred hblue hno (fun _ => const_fin n) fun _ => ih
  have h2 : Reach k B idx (.mk fin) := H.stepB hidx hred hblue hno const_fin h1
  have h3 := H.pt hkr hidx
  obtain ⟨d, hd, c, hg, hL, -⟩ : ∃ d ∈ Pt k idx, ∃ c : K → Tree V K, Good B idx (.node d c) ∧
      L (.node d c) (.mk fun _ => .mk fin) univ ∧ True := by
    by_contra hcon
    refine H.stepA hidx (f := fun _ => .mk fin) (fun _ => h2) subset_rfl
      (h3.mono fun d hd => ⟨hd, ?_⟩)
    rintro ⟨c, a1, a2, -⟩
    exact hcon ⟨d, hd, c, a1, a2, trivial⟩
  obtain ⟨X, hX, hX'⟩ := exists_red H.hk H.hKk H.hKi H.dir hg hL
  have hne := H.ne
  refine ⟨X, ?_, hX'⟩
  have h4 := H.type_ge hK hg hX (ty_top (κ := k.ord) ?_)
    (p := top (c (Classical.arbitrary K))) (hg.2.1 _).2.1
  · exact h4.trans (TailCalculus.tp_mono inter_subset_left)
  · exact lt_ord.2 (by simpa using one_lt_aleph0.trans H.hk)

end Stat

section Instance

theorem mk_tree {V K : Type u} {m : Cardinal.{u}} (hm : ℵ₀ ≤ m) (hV : #V = m) (hK : m ^ #K = m) :
    #(Tree V K) ≤ m := by
  let β : V ⊕ V → Type u := Sum.elim (fun _ => PEmpty) fun _ => K
  let F : Tree V K → WType β := fun η => Tree.rec (motive := fun _ => WType β)
    (fun x => ⟨Sum.inl x, PEmpty.elim⟩) (fun d _ ih => ⟨Sum.inr d, ih⟩) η
  have hF : Function.Injective F := by
    intro η
    induction η with
    | leaf x =>
      rintro (y | ⟨d, c⟩) h
      · have h1 : (Sum.inl x : V ⊕ V) = Sum.inl y := (WType.mk.inj h).1
        rw [Sum.inl.inj h1]
      · have h1 : (Sum.inl x : V ⊕ V) = Sum.inr d := (WType.mk.inj h).1
        cases h1
    | node d c ih =>
      rintro (y | ⟨d', c'⟩) h
      · have h1 : (Sum.inr d : V ⊕ V) = Sum.inl y := (WType.mk.inj h).1
        cases h1
      · have h1 : (Sum.inr d : V ⊕ V) = Sum.inr d' := (WType.mk.inj h).1
        obtain rfl := Sum.inr.inj h1
        have h2 : (fun i => F (c i)) = fun i => F (c' i) := eq_of_heq (WType.mk.inj h).2
        rw [show c = c' from funext fun i => ih i (congrFun h2 i)]
  refine (mk_le_of_injective hF).trans (WType.cardinalMk_le_of_le ?_)
  have h1 : ∀ a : V ⊕ V, m ^ #(β a) ≤ m := by
    rintro (a | a)
    · simpa [β] using one_lt_aleph0.le.trans hm
    · exact hK.le
  refine (sum_le_sum _ _ h1).trans ?_
  rw [sum_const', mk_sum, Cardinal.lift_id, hV, add_eq_self hm, mul_eq_self hm]

/-- **`κ⁺ → (κ ^ (ω + 2), κ + 2)²`** for `κ = q⁺ = 2 ^ q` and `2 ^ κ = κ⁺`. Known: for regular `κ`,
`(2^{<κ})⁺ → (κ ^ (ω + 2) + 1, κ + n)²` in ZFC is Baumgartner–Hajnal–Todorčević 1993, Thm 4.1. -/
theorem base {q : Cardinal.{u}} (hq : ℵ₀ ≤ q) (h1 : (2 : Cardinal.{u}) ^ q = succ q)
    (h2 : (2 : Cardinal.{u}) ^ succ q = succ (succ q)) :
    _root_.OrdinalRamsey (succ (succ q)).ord ((succ q).ord ^ (ω + 2 : Ordinal.{u}))
      ((succ q).ord + 2) := by
  classical
  intro red blue hc
  obtain rfl : red = blueᶜ := hc.symm.compl_eq.symm
  by_contra hcon
  push Not at hcon
  obtain ⟨hnr, hnb⟩ := hcon
  have hq1 : ℵ₀ ≤ succ q := hq.trans (le_succ q)
  have hkr : (succ q).IsRegular := isRegular_succ hq
  have := ManyTop.regularOrder (isRegular_succ hq1)
  have hV : #(succ (succ q)).ord.ToType = succ (succ q) := mk_ord_toType _
  have hKk : #(succ q).ord.ToType = succ q := mk_ord_toType _
  have hKt : typeLT (succ q).ord.ToType = (succ q).ord := type_toType _
  have hKi : ∀ j : (succ q).ord.ToType, #(Iio j) < succ q := fun j => by
    simpa using mk_Iio_lt j (by simp)
  have H : Setup (succ (succ q)).ord.ToType (succ q).ord.ToType (succ q) :=
    { hk := hq.trans_lt (lt_succ q)
      hKk := hKk
      hKi := hKi
      dir := fun s hs => by
        by_contra hcon
        push Not at hcon
        have h3 : IsCofinal s := fun j => by
          obtain ⟨i, hi, h⟩ := hcon j
          exact ⟨i, hi, h.le⟩
        have h4 := Order.cof_le h3
        rw [Ordinal.cof_toType, hkr.cof_ord] at h4
        exact absurd hs (not_lt.2 h4)
      hkV := by rw [hV]; exact lt_succ _
      hS := ExtensionTheorem.mk_small_subsets hq ((natCast_le_aleph0 (n := 2)).trans hq1) hV
        (by rw [← h1, ← power_mul, mul_eq_self hq])
      hI := fun b => lt_succ_iff.1 (by simpa using mk_Iio_lt b (by simp)) }
  have hT : #(Tree (succ (succ q)).ord.ToType (succ q).ord.ToType) ≤
      #(succ (succ q)).ord.ToType := by
    rw [hV]
    exact mk_tree (hq1.trans (le_succ _)) hV (by rw [hKk, ← h2, ← power_mul, mul_eq_self hq1])
  obtain ⟨idx⟩ := hT
  -- a stationary set is too large to be a clique
  have big : ∀ (S : Set (succ (succ q)).ord.ToType), IsStationary S →
      ∀ β : Ordinal.{u}, β.card ≤ succ q → ∃ T ⊆ S, typeLT T = β := by
    intro S hS β hβ
    refine exists_subset_type_eq (le_of_lt ?_)
    have h3 : β.card < #S := (lt_succ_iff.2 hβ).trans_le (hV.ge.trans (mk_of_isStationary hS))
    exact (lt_ord.2 h3).trans_le (ord_le_type (α := S) (· < ·))
  have clique : ∀ (G : SimpleGraph (succ (succ q)).ord.ToType) (S : Set _),
      (∀ x ∈ S, ∀ y ∈ S, x < y → G.Adj x y) → G.IsClique S := by
    intro G S h x hx y hy hxy
    rcases lt_or_gt_of_ne hxy with h3 | h3
    · exact h x hx y hy h3
    · exact (h y hy x hx h3).symm
  have hc2 : ((succ q).ord + 2).card ≤ succ q := by
    rw [card_add, card_ord]
    exact add_le_of_le hq1 le_rfl ((by simp :
      (2 : Ordinal.{u}).card ≤ ℵ₀).trans hq1)
  have hcr : ((succ q).ord ^ (ω + 2 : Ordinal.{u})).card ≤ succ q := by
    refine (card_opow_le _ _).trans (max_le hq1 (max_le (by rw [card_ord]) ?_))
    rw [card_add, card_omega0]
    exact add_le_of_le hq1 hq1 ((by simp :
      (2 : Ordinal.{u}).card ≤ ℵ₀).trans hq1)
  obtain ⟨X, hX, hX'⟩ := H.red (B := blue.Adj) (idx := idx) hkr hKt idx.injective
    (fun S hS => by
      by_contra hcon
      push Not at hcon
      obtain ⟨T, hT, h3⟩ := big S hS _ hc2
      exact hnb T (clique blue T fun x hx y hy hxy => hcon x (hT hx) y (hT hy) hxy) h3)
    (fun S hS => by
      by_contra hcon
      push Not at hcon
      obtain ⟨T, hT, h3⟩ := big S hS _ hcr
      exact hnr T (clique _ T fun x hx y hy hxy => (SimpleGraph.compl_adj _ _ _).2
        ⟨hxy.ne, hcon x (hT hx) y (hT hy) hxy⟩) h3)
    (by
      rintro ⟨p, b, b', hp, hpb, hbb, hB⟩
      have hm : StrictMono p := fun i j hij => (hp i j hij).1
      have t1 : TailCalculus.tp (range p) = (succ q).ord :=
        (hm.orderIso _).ordinalType_congr.symm.trans hKt
      have t2 : ∀ x : (succ (succ q)).ord.ToType, TailCalculus.tp {x} = 1 := fun x =>
        type_eq_one_of_unique _
      have t3 : TailCalculus.tp ((range p ∪ {b}) ∪ {b'}) = (succ q).ord + 2 := by
        rw [TailCalculus.tp_union, TailCalculus.tp_union, t1, t2, t2, add_assoc, one_add_one_eq_two]
        · rintro _ ⟨i, rfl⟩ y rfl; exact (hpb i).1
        · rintro x (⟨i, rfl⟩ | rfl) y rfl
          · exact (hpb i).1.trans hbb
          · exact hbb
      refine hnb _ (clique blue _ ?_) t3
      rintro x ((⟨i, rfl⟩ | rfl) | rfl) y ((⟨j, rfl⟩ | rfl) | rfl) hxy
      · exact (hp i j (hm.lt_iff_lt.1 hxy)).2
      · exact (hpb i).2.1
      · exact (hpb i).2.2
      · exact absurd hxy (not_lt.2 (hpb j).1.le)
      · exact absurd hxy (lt_irrefl _)
      · exact hB
      · exact absurd hxy (not_lt.2 ((hpb j).1.trans hbb).le)
      · exact absurd hxy (not_lt.2 hbb.le)
      · exact absurd hxy (lt_irrefl _))
  obtain ⟨T, hT, h3⟩ := exists_subset_type_eq hX
  exact hnr T (clique _ T fun x hx y hy hxy => (SimpleGraph.compl_adj _ _ _).2
    ⟨hxy.ne, hX' x (hT hx) y (hT hy) hxy⟩) h3

/-- **The base relation of Part 3.** -/
theorem base_omega_two (h : Cardinal.GCH) :
    _root_.OrdinalRamsey (ω_ 2) (ω_ 1 ^ (ω + 2 : Ordinal.{u})) (ω_ 1 + 2) := by
  obtain ⟨h0, h1⟩ := ExtensionTheorem.gch_arith.{u} h
  have e1 := ExtensionTheorem.succ_aleph0.{u}
  have := base (q := (ℵ₀ : Cardinal.{u})) le_rfl (by rw [h0, e1])
    (by rw [e1, h1, StationaryPattern.succ_one])
  rwa [e1, StationaryPattern.succ_one, ord_aleph, ord_aleph] at this

end Instance
end BHTTree

namespace Erdos1172

/-- **Erdős Problem 1172, Part 3**, exactly as stated upstream. -/
theorem erdos_1172.part3 :
    GCH → OrdinalRamsey (ω_ 2) (ω_ 1 ^ (ω + 2) + 2) (ω_ 1 + 2) := fun h =>
  ExtensionTheorem.part3_of_base h (BHTTree.base_omega_two h)

end Erdos1172

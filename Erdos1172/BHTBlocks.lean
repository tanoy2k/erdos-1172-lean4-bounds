import Erdos1172.ExactDeclarationCoverage

/-!
# Block trees for `ω₂ → (ω₁ ^ (ω + 2), ω₁ + 2)²` (Erdős #1172, thread A, iteration 8)

A forcing-free replacement for Baumgartner–Hajnal–Todorčević 1993, Claim 4.4. A block is a point, or
a guide `g` with a family of blocks indexed by a set of countable ordinals. `Al b φ` says that almost
all points of `b` satisfy `φ` (at every node, all but countably many children).
-/

open Cardinal Ordinal Set
universe u

namespace BHT
open TailCalculus OrdinalPartition ExtensionTheorem

inductive Blk (X I : Type u) : Type u
  | pt (x : X) : Blk X I
  | node (g : X) (A : Set I) (c : I → Blk X I) : Blk X I

variable {X I : Type u}

def gd : Blk X I → X
  | .pt x => x
  | .node g _ _ => g

def Al : Blk X I → (X → Prop) → Prop
  | .pt x, φ => φ x
  | .node _ A c, φ => {i | i ∈ A ∧ ¬ Al (c i) φ}.Countable

theorem cm {A B : Set I} (hB : B.Countable) (h : ∀ i ∈ A, i ∈ B) : A.Countable := hB.mono h

theorem Al.mono {b : Blk X I} {φ ψ : X → Prop} (h : ∀ w, φ w → ψ w) (hb : Al b φ) : Al b ψ := by
  induction b with
  | pt x => exact h x hb
  | node g A c ih => exact cm (I := I) hb fun i hi => ⟨hi.1, fun h' => hi.2 (ih i h')⟩

theorem Al.ball {b : Blk X I} {ι : Type*} {S : Set ι} (hS : S.Countable) {φ : ι → X → Prop}
    (h : ∀ s ∈ S, Al b (φ s)) : Al b fun w => ∀ s ∈ S, φ s w := by
  induction b with
  | pt x => exact h
  | node g A c ih =>
    refine Set.Countable.mono (fun i hi => ?_) (hS.biUnion h)
    by_contra hcon
    simp only [mem_iUnion, not_exists] at hcon
    exact hi.2 (ih i fun s hs => not_not.1 fun h' => hcon s hs ⟨hi.1, h'⟩)

theorem Al.and {b : Blk X I} {φ ψ : X → Prop} (h : Al b φ) (h' : Al b ψ) :
    Al b fun w => φ w ∧ ψ w := by
  have := Al.ball (b := b) (S := (univ : Set Bool)) (countable_univ)
    (φ := fun s w => if s then φ w else ψ w) (by rintro (_ | _) - <;> simpa)
  exact this.mono fun w hw => ⟨by simpa using hw true trivial, by simpa using hw false trivial⟩

/-- `S` is positive in `b`. -/
def Pos (b : Blk X I) (S : X → Prop) : Prop := ¬ Al b fun w => ¬ S w

theorem Pos.exists {b : Blk X I} {S φ : X → Prop} (h : Pos b S) (h' : Al b φ) : ∃ w, S w ∧ φ w := by
  by_contra! hc
  exact h (h'.mono fun w hw hS => hc w hS hw)

/-- The part of `b` inside `S`. -/
def res (S : X → Prop) : Blk X I → Blk X I
  | .pt x => .pt x
  | .node g A c => .node g {i | i ∈ A ∧ Pos (c i) S} fun i => res S (c i)

@[simp] theorem gd_res (S : X → Prop) (b : Blk X I) : gd (res S b) = gd b := by cases b <;> rfl

theorem al_res {S φ : X → Prop} {b : Blk X I} (hp : Pos b S) (h : Al b fun w => S w → φ w) :
    Al (res S b) φ := by
  induction b with
  | pt x => exact h (not_not.1 hp)
  | node g A c ih =>
    exact cm (I := I) h fun i hi => ⟨hi.1.1, fun h' => hi.2 (ih i hi.1.2 h')⟩

/-- Hereditary restriction. -/
inductive RO : Blk X I → Blk X I → Prop
  | pt (x : X) : RO (.pt x) (.pt x)
  | node (g g' : X) (A A' : Set I) (c c' : I → Blk X I) (hA : A ⊆ A')
      (h : ∀ i ∈ A, RO (c i) (c' i)) : RO (.node g A c) (.node g' A' c')

theorem RO.refl (b : Blk X I) : RO b b := by
  induction b with
  | pt x => exact .pt x
  | node g A c ih => exact .node _ _ _ _ _ _ subset_rfl fun i _ => ih i

theorem RO.trans {a b c : Blk X I} (h : RO a b) (h' : RO b c) : RO a c := by
  induction h generalizing c with
  | pt x => exact h'
  | node g g' A A' d d' hA h ih =>
    cases h' with
    | node _ g'' _ A'' _ d'' hA' h'' =>
      exact .node _ _ _ _ _ _ (hA.trans hA') fun i hi => ih i hi (h'' i (hA hi))

theorem res_RO (S : X → Prop) (b : Blk X I) : RO (res S b) b := by
  induction b with
  | pt x => exact .pt x
  | node g A c ih => exact .node _ _ _ _ _ _ (fun i hi => hi.1) fun i _ => ih i

theorem RO.al {a b : Blk X I} (h : RO a b) {φ : X → Prop} (hb : Al b φ) : Al a φ := by
  induction h with
  | pt x => exact hb
  | node g g' A A' d d' hA h ih =>
    exact cm (I := I) hb fun i hi => ⟨hA hi.1, fun h' => hi.2 (ih i hi.1 h')⟩

variable [LinearOrder X] (G : SimpleGraph X)

def R (w t : X) : Prop := w < t ∧ G.Adj w t
def B (w t : X) : Prop := w < t ∧ Gᶜ.Adj w t
/-- `t` is red to almost all of `b`. -/
def U (b : Blk X I) (t : X) : Prop := Al b fun w => R G w t

theorem R_or_B {w t : X} (h : w < t) : R G w t ∨ B G w t := by
  by_cases hr : G.Adj w t
  · exact Or.inl ⟨h, hr⟩
  · exact Or.inr ⟨h, (SimpleGraph.compl_adj _ _ _).2 ⟨h.ne, hr⟩⟩

theorem not_R_of_B {w t : X} (h : B G w t) : ¬ R G w t := fun h' =>
  ((SimpleGraph.compl_adj _ _ _).1 h.2).2 h'.2

abbrev Req (X I : Type u) := X ⊕ Blk X I
variable (e : Req X I → X)

/-- Requirement `r` is registered below `t` and holds at `t`. -/
def D (r : Req X I) (t : X) : Prop := e r < t ∧ Sum.elim (fun l => B G l t) (fun p => U G p t) r

def Bd : Blk X I → X → Prop
  | .pt x, y => e (.inr (.pt x)) ≤ y
  | .node g A c, y => e (.inr (.node g A c)) ≤ y ∧ ∀ i ∈ A, Bd (c i) y

theorem Bd.self {b : Blk X I} {y : X} (h : Bd e b y) : e (.inr b) ≤ y := by
  cases b
  · exact h
  · exact h.1

/-- `b` lies before `t`: `t` is red to almost all of an original of `b` registered below `t`. -/
def Rel (b : Blk X I) (t : X) : Prop :=
  gd b < t ∧ ∃ b₀ y, RO b b₀ ∧ U G b₀ t ∧ y < t ∧ Bd e b₀ y

theorem Rel.U {b : Blk X I} {t : X} (h : Rel G e b t) : U G b t := by
  obtain ⟨-, b₀, y, h1, h2, -⟩ := h
  exact h1.al h2

def Good : Blk X I → Prop
  | .pt _ => True
  | .node g A c => (∀ i ∈ A, Good (c i)) ∧ (∀ i ∈ A, Rel G e (c i) g) ∧
      (∀ r, D G e r g → {i | i ∈ A ∧ ¬ D G e r (gd (c i))}.Countable) ∧
      ∀ x < g, {i | i ∈ A ∧ ¬ x < gd (c i)}.Countable

theorem Rel.of_RO {a b : Blk X I} {t : X} (h : Rel G e b t) (hab : RO a b) (hg : gd a = gd b) :
    Rel G e a t := by
  obtain ⟨h0, b₀, y, h1, h2⟩ := h
  exact ⟨hg ▸ h0, b₀, y, hab.trans h1, h2⟩

theorem Good.sub {g : X} {A A' : Set I} {c c' : I → Blk X I} (h : Good G e (.node g A c))
    (hA : A' ⊆ A) (hc : ∀ i ∈ A', Good G e (c' i) ∧ RO (c' i) (c i) ∧ gd (c' i) = gd (c i)) :
    Good G e (.node g A' c') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i hi => (hc i hi).1, fun i hi => (h2 i (hA hi)).of_RO G e (hc i hi).2.1 (hc i hi).2.2,
    fun r hr => (h3 r hr).mono ?_, fun x hx => (h4 x hx).mono ?_⟩ <;>
  · rintro i ⟨hi, h⟩
    rw [(hc i hi).2.2] at h
    exact ⟨hA hi, h⟩

theorem Good.res (S : X → Prop) {b : Blk X I} (h : Good G e b) : Good G e (res S b) := by
  induction b with
  | pt x => trivial
  | node g A c ih =>
    exact h.sub G e (fun i hi => hi.1) fun i hi => ⟨ih i (h.1 i hi.1), res_RO _ _, gd_res _ _⟩

/-- Descending on the left. -/
theorem Rel.left {g : X} {A : Set I} {c : I → Blk X I} {t : X} (hg : Good G e (.node g A c))
    (h : Rel G e (.node g A c) t) : {i | i ∈ A ∧ ¬ Rel G e (c i) t}.Countable := by
  obtain ⟨h0, b₀, y, h1, h2, h3, h4⟩ := h
  cases h1 with
  | node _ g' _ A' _ c' hA hc =>
    refine Set.Countable.mono (fun i hi => ?_) h2
    refine ⟨hA hi.1, fun h' => hi.2 ⟨((hg.2.1 i hi.1).1).trans h0, c' i, y, hc i hi.1, h', h3,
      h4.2 i (hA hi.1)⟩⟩

/-- Descending on the right. -/
theorem Rel.right {g : X} {A : Set I} {c : I → Blk X I} {b : Blk X I} (hg : Good G e (.node g A c))
    (h : Rel G e b g) : {i | i ∈ A ∧ ¬ Rel G e b (gd (c i))}.Countable := by
  obtain ⟨h0, b₀, y, h1, h2, h3, h4⟩ := h
  refine (((hg.2.2.2 _ h0).union (hg.2.2.2 _ h3)).union
    (hg.2.2.1 (.inr b₀) ⟨(h4.self e).trans_lt h3, h2⟩)).mono ?_
  rintro i ⟨hi, h⟩
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_not] at hcon
  exact h ⟨hcon.1.1 hi, b₀, y, h1, (hcon.2 hi).2, hcon.1.2 hi, h4⟩

/-- Blue relations to the guide are inherited by almost all points. -/
theorem Good.blue {b : Blk X I} (h : Good G e b) {l : X} (hl : B G l (gd b))
    (hel : e (.inl l) < gd b) : Al b fun w => B G l w := by
  induction b with
  | pt x => exact hl
  | node g A c ih =>
    refine cm (I := I) (h.2.2.1 (.inl l) ⟨hel, hl⟩) fun i hi => ⟨hi.1, fun h' => hi.2 ?_⟩
    exact ih i (h.1 i hi.1) h'.2 h'.1

theorem Good.lt {b : Blk X I} (h : Good G e b) {t : X} (ht : gd b < t) : Al b fun w => w < t := by
  induction b with
  | pt x => exact ht
  | node g A c ih =>
    refine cm (I := I) countable_empty fun i hi => hi.2 ?_
    exact ih i (h.1 i hi.1) ((h.2.1 i hi.1).1.trans ht)

end BHT

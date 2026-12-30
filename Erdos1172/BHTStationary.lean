import Erdos1172.BHTBlocks

/-! # Stationary selection of blocks (Erdős #1172, thread A, iteration 8)

`star`: the blue target `κ + 2` is used once, by pressing down maximal blue sets.
`build`: guides converging to a given guide. `kstep`: one step of the rank induction. -/

open Cardinal Ordinal Set
universe u

namespace BHT
open TailCalculus OrdinalPartition ExtensionTheorem

variable {X I : Type u} [LinearOrder X] [WellFoundedLT X] [IsRegularCardinalOrder X]

theorem stat_gt (hX : ℵ₀ < #X) {S : Set X} (hS : IsStationary S) (z : X) : ∃ t ∈ S, z < t := by
  by_contra! h
  exact ((mk_of_isStationary hS).trans (mk_le_mk_of_subset (t := Iic z) h)).not_gt
    (EndpointObstruction.mk_Iic_lt hX.le typeLT_eq z)

theorem stat_split (hX : ℵ₀ < #X) {S : Set X} {P : X → Prop} (hS : IsStationary S)
    (h : ¬ IsStationary {x | x ∈ S ∧ ¬ P x}) : IsStationary {x | x ∈ S ∧ P x} := by
  classical
  obtain ⟨b, hb⟩ := exists_stationary_fibre hX hS (B := ULift.{u} Bool)
    ((mk_lt_aleph0 _).trans hX) fun x => ⟨decide (P x)⟩
  rcases b with ⟨_ | _⟩
  · refine absurd (hb.mono ?_) h
    intro x hx
    have h2 : (⟨decide (P x)⟩ : ULift.{u} Bool) = ⟨false⟩ := hx.2
    exact ⟨hx.1, by simpa using h2⟩
  · refine hb.mono ?_
    intro x hx
    have h2 : (⟨decide (P x)⟩ : ULift.{u} Bool) = ⟨true⟩ := hx.2
    exact ⟨hx.1, by simpa using h2⟩

theorem nonstat_union (hX : ℵ₀ < #X) {ι : Type u} (hι : #ι < #X) {f : ι → Set X}
    (h : ∀ i, ¬ IsStationary (f i)) : ¬ IsStationary (⋃ i, f i) := by
  have hc : Order.cof X = #X := Order.cof_eq_cardinalMk
  rw [isStationary_iUnion_iff (hc ▸ hX.ne') (by simpa [hc] using hι)]
  simpa using h

theorem press (hX : ℵ₀ < #X) {S : Set X} {Q : X → X → Prop} (hS : IsStationary S)
    (h : ∀ x ∈ S, ∃ y < x, Q y x) : ∃ y, IsStationary {x | x ∈ S ∧ Q y x} := by
  choose! f hf hQ using h
  obtain ⟨y, hy⟩ := exists_isStationary_preimage_singleton
    (by rw [Order.cof_eq_cardinalMk]; exact hX.ne') hS hf
  exact ⟨y, hy.mono fun x hx => ⟨hx.1, by have := hQ x hx.1; rwa [show f x = y from hx.2] at this⟩⟩

theorem mk_Iio_lt' (hX : ℵ₀ < #X) (z : X) : #(Iio z) < #X :=
  (mk_le_mk_of_subset fun _ h => (mem_Iio.1 h).le).trans_lt
    (EndpointObstruction.mk_Iic_lt hX.le typeLT_eq z)

variable {G : SimpleGraph X}

theorem stat_blue (hr : ∀ S, G.IsClique S → #S < #X) {T : Set X} (hT : IsStationary T) :
    ∃ β ∈ T, ∃ γ ∈ T, B G β γ := by
  by_contra! h
  refine (hr T ?_).not_ge (mk_of_isStationary hT)
  intro x hx y hy hxy
  rcases lt_or_gt_of_ne hxy with h' | h'
  · exact ((R_or_B G h').resolve_right (h x hx y hy)).2
  · exact ((R_or_B G h').resolve_right (h y hy x hx)).2.symm

theorem blue_deg (hX : ℵ₀ < #X) (hr : ∀ S, G.IsClique S → #S < #X) (T : Set X) :
    ¬ IsStationary {γ | γ ∈ T ∧ ¬ IsStationary {δ | δ ∈ T ∧ B G γ δ}} := by
  intro hS
  have h1 : ¬ IsStationary {δ | δ ∈ {γ | γ ∈ T ∧ ¬ IsStationary {δ | δ ∈ T ∧ B G γ δ}} ∧
      ¬ ∀ γ < δ, γ ∈ T ∧ ¬ IsStationary {δ | δ ∈ T ∧ B G γ δ} → ¬ B G γ δ} := by
    intro h
    obtain ⟨γ, hγ⟩ := press (Q := fun γ δ => (γ ∈ T ∧ ¬ IsStationary {δ | δ ∈ T ∧ B G γ δ}) ∧
      B G γ δ) hX h fun δ hδ => by
        have := hδ.2; push Not at this
        obtain ⟨γ, h1, h2, h3⟩ := this
        exact ⟨γ, h1, h2, h3⟩
    obtain ⟨δ, hδ⟩ := hγ.nonempty
    exact hδ.2.1.2 (hγ.mono fun x hx => ⟨hx.1.1.1, hx.2.2⟩)
  obtain ⟨β, hβ, γ, hγ, h⟩ := stat_blue hr (stat_split hX hS h1)
  exact hγ.2 β h.1 hβ.1 h

theorem tp_pair {x y : X} (h : x < y) : tp ({x} ∪ {y} : Set X) = 2 := by
  rw [tp_union (by rintro a rfl b rfl; exact h)]
  have h1 : ∀ z : X, tp ({z} : Set X) = 1 := fun z => by simp [tp]
  rw [h1, h1, one_add_one_eq_two]

variable {e : Req X I → X}

theorem star (hX : ℵ₀ < #X)
    (hS : ∀ b : X, #{F : Set X // F ⊆ Iio b ∧ #F < Order.succ ℵ₀} < #X)
    (hr : ∀ S, G.IsClique S → #S < #X) (hb : ¬ Has Gᶜ ((Order.succ (ℵ₀ : Cardinal.{u})).ord + 2) univ)
    {T : Set X} (hT : IsStationary T) (hcof : ∀ a ∈ T, Order.succ ℵ₀ ≤ Order.cof (Iio a))
    (z : X → Blk X I) (hz : ∀ β ∈ T, Good G e (z β) ∧ gd (z β) = β)
    (PP : X → (X → Prop) → Prop) (h1 : ∀ β ∈ T, PP β fun _ => True)
    (h2 : ∀ β ∈ T, ∀ S φ, PP β S → Al (z β) φ → ∃ w, S w ∧ φ w)
    (h3 : ∀ β ∈ T, ∀ S, PP β S →
      ¬ IsStationary {δ | δ ∈ T ∧ β < δ ∧ ¬ PP β fun w => S w ∧ B G w δ}) : False := by
  have hT1 : IsStationary {β | β ∈ T ∧ ∀ l < β, e (.inl l) < β} := by
    refine stat_split hX hT fun h => ?_
    obtain ⟨l, hl⟩ := press (Q := fun l β => β ≤ e (.inl l)) hX h fun β hβ => by
      have := hβ.2; push Not at this; exact this
    obtain ⟨t, ht, h'⟩ := stat_gt hX hl (e (.inl l))
    exact ht.2.not_gt h'
  set T1 := {β | β ∈ T ∧ ∀ l < β, e (.inl l) < β}
  have hT2 : IsStationary {γ | γ ∈ T1 ∧ ∀ β < γ, β ∈ T1 → PP β fun w => True ∧ B G w γ} := by
    refine stat_split hX hT1 fun h => ?_
    obtain ⟨β, hβ⟩ := press (Q := fun β γ => β < γ ∧ β ∈ T1 ∧ ¬ PP β fun w => True ∧ B G w γ)
      hX h fun γ hγ => by
        have := hγ.2; push Not at this
        obtain ⟨β, h1, h2, h3⟩ := this
        exact ⟨β, h1, h1, h2, h3⟩
    obtain ⟨γ, hγ⟩ := hβ.nonempty
    exact h3 β hγ.2.2.1.1 _ (h1 β hγ.2.2.1.1) (hβ.mono fun x hx => ⟨hx.1.1.1, hx.2.1, hx.2.2.2⟩)
  set T2 := {γ | γ ∈ T1 ∧ ∀ β < γ, β ∈ T1 → PP β fun w => True ∧ B G w γ}
  have hT3 := stat_split hX hT2 (blue_deg hX hr T2)
  set T3 := {γ | γ ∈ T2 ∧ IsStationary {δ | δ ∈ T2 ∧ B G γ δ}}
  have hd : ∀ γ ∈ T3, ∃ δ, B G γ δ ∧
      ∀ β < γ, β ∈ T1 → PP β fun w => (True ∧ B G w γ) ∧ B G w δ := by
    intro γ hγ
    by_contra! hcon
    refine nonstat_union hX (mk_Iio_lt' hX γ) (f := fun β => {δ | β.1 ∈ T1 ∧ δ ∈ T ∧ β.1 < δ ∧
      ¬ PP β.1 fun w => (True ∧ B G w γ) ∧ B G w δ}) (fun β => ?_) (hγ.2.mono ?_)
    · intro h
      obtain ⟨δ, hδ⟩ := h.nonempty
      exact h3 β.1 hδ.1.1 _ (hγ.1.2 β.1 β.2 hδ.1) (h.mono fun x hx => hx.2)
    · intro δ hδ
      obtain ⟨β, h, h', h''⟩ := hcon δ hδ.2
      exact mem_iUnion.2 ⟨⟨β, h⟩, h', hδ.1.1.1, h.trans hδ.2.1, h''⟩
  choose! d hd hdP using hd
  have hM : ∀ γ, ∃ L, Maximal (· ∈ {S : Set X | S ⊆ {w | B G w γ ∧ B G w (d γ)} ∧ Gᶜ.IsClique S}) L := by
    intro γ
    refine zorn_subset _ fun c hc hch => ⟨⋃₀ c, ⟨sUnion_subset fun s hs => (hc hs).1, ?_⟩,
      fun s => subset_sUnion_of_mem⟩
    rintro x ⟨s, hs, hx⟩ y ⟨r, hr, hy⟩ hxy
    rcases hch.total hs hr with h | h
    · exact (hc hr).2 (h hx) hy hxy
    · exact (hc hs).2 hx (h hy) hxy
  choose L hL using hM
  have hLκ : ∀ γ ∈ T3, #(L γ) < Order.succ ℵ₀ := fun γ hγ => by
    by_contra! h
    obtain ⟨S, hSL, hSt⟩ := exists_subset_tp (L γ) (a := (Order.succ (ℵ₀ : Cardinal.{u})).ord)
      (by rw [ord_le]; simpa [tp] using h)
    refine hb (Has.glue (A := L γ) (K := {γ} ∪ {d γ}) ⟨S, hSL, (hL γ).prop.2.subset hSL, hSt⟩ ?_
      (tp_pair (hd γ hγ).1) ?_)
    · rintro x (rfl | rfl) y (rfl | rfl) hxy
      · exact absurd rfl hxy
      · exact (hd _ hγ).2
      · exact (hd _ hγ).2.symm
      · exact absurd rfl hxy
    · rintro x hx k (rfl | rfl)
      · exact ((hL _).prop.1 hx).1
      · exact ((hL _).prop.1 hx).2
  classical
  obtain ⟨T4, hT43, hT4, L₀, hTL⟩ := reflect hX (Order.le_succ _) hS hT3
    (fun a ha => hcof a ha.1.1.1) (fun γ => if γ ∈ T3 then L γ else ∅) (fun a => by
      split_ifs with h
      · exact ⟨fun x hx => ((hL a).prop.1 hx).1.1, hLκ a h⟩
      · exact ⟨empty_subset _, by simpa using aleph0_pos.trans_le (Order.le_succ _)⟩)
  replace hTL : ∀ a ∈ T4, L a = L₀ := fun a ha => by
    have := hTL a ha
    rwa [ite_eq_left (hT43 ha)] at this
  obtain ⟨β, hβ, γ, hγ, hβγ⟩ := stat_blue hr hT4
  have hβ3 := hT43 hβ
  have hc : L₀.Countable := by
    rw [← le_aleph0_iff_set_countable, ← Order.lt_succ_iff, ← hTL β hβ]; exact hLκ β hβ3
  obtain ⟨hg, hgd⟩ := hz β hβ3.1.1.1
  have hal : Al (z β) fun w => ∀ l ∈ L₀, B G l w := Al.ball hc fun l hl => by
    rw [← hTL β hβ] at hl
    have hl' := ((hL β).prop.1 hl).1
    exact hg.blue G e (by rwa [hgd]) (by rw [hgd]; exact hβ3.1.1.2 l hl'.1)
  obtain ⟨w, ⟨⟨-, hwγ⟩, hwd⟩, hw⟩ := h2 β hβ3.1.1.1 _ _ (hdP γ (hT43 hγ) β hβγ.1 hβ3.1.1) hal
  rw [← hTL γ hγ] at hw
  have hins : insert w (L γ) ∈
      {S : Set X | S ⊆ {w | B G w γ ∧ B G w (d γ)} ∧ Gᶜ.IsClique S} :=
    ⟨insert_subset ⟨hwγ, hwd⟩ (hL γ).prop.1,
      (hL γ).prop.2.insert fun l hl _ => (hw l hl).2.symm⟩
  exact lt_irrefl w (hw w ((hL γ).le_of_ge hins (subset_insert _ _) (mem_insert _ _))).1

omit [IsRegularCardinalOrder X] in
theorem Bd.mono {b : Blk X I} {y y' : X} (h : Bd e b y) (hy : y ≤ y') : Bd e b y' := by
  induction b with
  | pt x => exact le_trans h hy
  | node g A c ih => exact ⟨h.1.trans hy, fun i hi => ih i (h.2 i hi)⟩

theorem exists_bound {ι : Type u} (hι : #ι < #X) (f : ι → X) : ∃ y, ∀ i, f i < y := by
  have h : ¬ IsCofinal (range f) := fun h =>
    ((Order.cof_le h).trans mk_range_le).not_gt (by rwa [Order.cof_eq_cardinalMk])
  obtain ⟨y, hy⟩ := not_isCofinal_iff.1 h
  exact ⟨y, fun i => hy _ ⟨i, rfl⟩⟩

theorem exists_Bd (hI : #I < #X) (b : Blk X I) : ∃ y, Bd e b y := by
  induction b with
  | pt x => exact ⟨_, le_rfl⟩
  | node g A c ih =>
    choose y hy using ih
    obtain ⟨y', hy'⟩ := exists_bound hI y
    refine ⟨max y' (e (.inr (.node g A c))), le_max_right _ _, fun i _ => (hy i).mono ?_⟩
    exact (hy' i).le.trans (le_max_left _ _)

variable (G e) in
/-- Every stationary part of `W` has a good block of kind `K` with stationarily many red tops. -/
def PK (W : Set X) (K : Blk X I → Prop) : Prop := ∀ T ⊆ W, IsStationary T →
  ∃ b, Good G e b ∧ K b ∧ gd b ∈ T ∧ IsStationary {t | t ∈ T ∧ U G b t}

theorem next [Nonempty I] (hX : ℵ₀ < #X) (hI : #I < #X)
    (hS : ∀ b : X, #{F : Set X // F ⊆ Iio b ∧ #F < Order.succ ℵ₀} < #X)
    (he : Function.Injective e) {W : Set X}
    (hcof : ∀ a ∈ W, Order.succ ℵ₀ ≤ Order.cof (Iio a)) {K : I → Blk X I → Prop}
    (hP : ∀ i, PK G e W (K i)) {T : Set X} (hTW : T ⊆ W) :
    ¬ IsStationary {β | β ∈ T ∧ ∃ i, ∃ y < β, ∃ C : Set (Req X I), C.Countable ∧
      (∀ r ∈ C, D G e r β) ∧ ∀ b, Good G e b → K i b → gd b ∈ T → y < gd b →
        (∀ r ∈ C, D G e r (gd b)) → ¬ Rel G e b β} := by
  classical
  intro hB
  set S := {β | β ∈ T ∧ ∃ i, ∃ y < β, ∃ C : Set (Req X I), C.Countable ∧
      (∀ r ∈ C, D G e r β) ∧ ∀ b, Good G e b → K i b → gd b ∈ T → y < gd b →
        (∀ r ∈ C, D G e r (gd b)) → ¬ Rel G e b β} with hSdef
  have h : ∀ β ∈ S, ∃ i, ∃ y < β, ∃ C : Set (Req X I), C.Countable ∧
      (∀ r ∈ C, D G e r β) ∧ ∀ b, Good G e b → K i b → gd b ∈ T → y < gd b →
        (∀ r ∈ C, D G e r (gd b)) → ¬ Rel G e b β := fun β hβ => hβ.2
  choose! i y hy C hC hCD hbad using h
  obtain ⟨i₀, hi₀⟩ := exists_stationary_fibre hX hB hI i
  obtain ⟨y₀, hy₀⟩ := press (Q := fun v x => y x = v) hX hi₀ fun x hx => ⟨y x, hy x hx.1, rfl⟩
  obtain ⟨T4, hT43, hT4, L₀, hTL⟩ := reflect hX (Order.le_succ _) hS hy₀
    (fun a ha => hcof a (hTW ha.1.1.1)) (fun γ => if γ ∈ S then e '' C γ else ∅) (fun a => by
      split_ifs with h
      · refine ⟨?_, ?_⟩
        · rintro _ ⟨r, hr, rfl⟩; exact (hCD a h r hr).1
        · exact Order.lt_succ_iff.2 (le_aleph0_iff_set_countable.2 ((hC a h).image e))
      · exact ⟨empty_subset _, by simpa using aleph0_pos.trans_le (Order.le_succ _)⟩)
  have hS4 : ∀ a ∈ T4, a ∈ S := fun a ha => (hT43 ha).1.1
  replace hTL : ∀ a ∈ T4, e '' C a = L₀ := fun a ha => by
    have := hTL a ha
    rwa [ite_eq_left (hS4 a ha)] at this
  obtain ⟨b, hb, hbK, hbT, hbU⟩ := hP i₀ T4 (fun a ha => hTW (hS4 a ha).1) hT4
  obtain ⟨y', hy'⟩ := exists_Bd (e := e) hI b
  obtain ⟨t, ⟨ht, htU⟩, hlt⟩ := stat_gt hX hbU (max y' (gd b))
  refine hbad t (hS4 t ht) b hb ?_ (hS4 _ hbT).1 ?_ (fun r hr => ?_)
    ⟨(le_max_right _ _).trans_lt hlt, b, y', .refl b, htU, (le_max_left _ _).trans_lt hlt, hy'⟩
  · rw [show i t = i₀ from (hT43 ht).1.2]; exact hbK
  · rw [(hT43 ht).2, ← (hT43 hbT).2]; exact hy _ (hS4 _ hbT)
  · have : e r ∈ e '' C (gd b) := by rw [hTL _ hbT, ← hTL _ ht]; exact ⟨r, hr, rfl⟩
    obtain ⟨r', hr', h⟩ := this
    exact he h ▸ hCD _ (hS4 _ hbT) r' hr'

theorem build [LinearOrder I] [Nonempty I] (hX : ℵ₀ < #X) (hI : #I < #X)
    (hS : ∀ b : X, #{F : Set X // F ⊆ Iio b ∧ #F < Order.succ ℵ₀} < #X)
    (hIc : ∀ i : I, (Iic i).Countable) (hIX : ∀ β : X, ∃ ν : X → I, InjOn ν (Iio β))
    (he : Function.Injective e) {W : Set X}
    (hcof : ∀ a ∈ W, Order.succ ℵ₀ ≤ Order.cof (Iio a)) {K : I → Blk X I → Prop}
    (hP : ∀ i, PK G e W (K i)) {T : Set X} (hTW : T ⊆ W) (hT : IsStationary T) :
    ∃ T' ⊆ T, IsStationary T' ∧ ∀ β ∈ T', ∃ c : I → Blk X I,
      (∀ i, K i (c i)) ∧ Good G e (.node β univ c) := by
  let P : X → Prop := fun β => ∀ i, ∀ y < β, ∀ C : Set (Req X I),
    C.Countable → (∀ r ∈ C, D G e r β) → ∃ b, Good G e b ∧ K i b ∧ gd b ∈ T ∧ y < gd b ∧
        (∀ r ∈ C, D G e r (gd b)) ∧ Rel G e b β
  refine ⟨{x | x ∈ T ∧ P x}, fun x hx => hx.1, stat_split hX hT ?_, ?_⟩
  · refine fun h => next hX hI hS he hcof hP hTW (h.mono fun β hβ => ⟨hβ.1, ?_⟩)
    have := hβ.2
    simp only [P] at this
    push Not at this
    exact this
  · rintro β ⟨hβ, h⟩
    obtain ⟨ν, hν⟩ := hIX β
    have hy : ∀ i, ∃ y < β, ∀ x < β, ν x ≤ i → x < y := fun i => by
      have hcnt : {x | x < β ∧ ν x ≤ i}.Countable :=
        MapsTo.countable_of_injOn (f := ν) (t := Iic i) (fun x hx => hx.2)
          (fun x hx y hy hxy => hν hx.1 hy.1 hxy) (hIc i)
      obtain ⟨y, hy, h'⟩ := exists_common_cut (ι := {x | x < β ∧ ν x ≤ i}) (y := β)
        ((Order.lt_succ_iff.2 (le_aleph0_iff_set_countable.2 hcnt)).trans_le (hcof β (hTW hβ)))
        (fun x => x.1) fun x => x.2.1
      exact ⟨y, hy, fun x hx hi => h' ⟨x, hx, hi⟩⟩
    choose y hyβ hy using hy
    have hC : ∀ i, {r | D G e r β ∧ ν (e r) ≤ i}.Countable := fun i => by
      refine MapsTo.countable_of_injOn (f := fun r => ν (e r)) (t := Iic i) (fun r hr => hr.2)
        (fun r hr s hs hrs => he (hν hr.1.1 hs.1.1 hrs)) (hIc i)
    choose c hc1 hc2 hc3 hc4 hc5 hc6 using fun i => h i (y i) (hyβ i) _ (hC i) fun r hr => hr.1
    refine ⟨c, hc2, fun i _ => hc1 i, fun i _ => hc6 i, fun r hr => ?_, fun x hx => ?_⟩
    · refine cm (I := I) (hIc (ν (e r))) fun i hi => ?_
      by_contra hcon
      exact hi.2 (hc5 i r ⟨hr, (not_le.1 hcon).le⟩)
    · refine cm (I := I) (hIc (ν x)) fun i hi => ?_
      by_contra hcon
      exact hi.2 ((hy i x hx (not_le.1 hcon).le).trans (hc4 i))

/-! ### Ranks -/

def Rk : ℕ → Blk X I → Prop
  | 0, b => ∃ x, b = .pt x
  | n + 1, b => ∃ g A c, b = .node g A c ∧ ¬ A.Countable ∧ ∀ i ∈ A, Rk n (c i)

/-- Children of rank `f i`; for each `m ∈ N` uncountably many of rank at least `m`. -/
def Kf (f : I → ℕ) (N : Set ℕ) (b : Blk X I) : Prop :=
  ∃ g A c, b = .node g A c ∧ (∀ i ∈ A, Rk (f i) (c i)) ∧ ∀ m ∈ N, ¬ {i | i ∈ A ∧ m ≤ f i}.Countable

omit [LinearOrder X] [WellFoundedLT X] [IsRegularCardinalOrder X] in
theorem Rk.pos {n : ℕ} {b : Blk X I} (h : Rk n b) : Pos b fun _ => True := by
  induction n generalizing b with
  | zero => obtain ⟨x, rfl⟩ := h; exact fun h => h trivial
  | succ n ih =>
    obtain ⟨g, A, c, rfl, hA, h⟩ := h
    exact fun h' => hA (cm (I := I) h' fun i hi => ⟨hi, ih (h i hi)⟩)

omit [LinearOrder X] [WellFoundedLT X] [IsRegularCardinalOrder X] in
theorem Rk.res {n : ℕ} {b : Blk X I} (h : Rk n b) {S : X → Prop} (hp : Pos b S) :
    Rk n (res S b) := by
  induction n generalizing b with
  | zero => obtain ⟨x, rfl⟩ := h; exact ⟨x, rfl⟩
  | succ n ih =>
    obtain ⟨g, A, c, rfl, hA, h⟩ := h
    exact ⟨g, _, _, rfl, hp, fun i hi => ih (h i hi.1) hi.2⟩

theorem kstep [LinearOrder I] [Nonempty I] (hX : ℵ₀ < #X) (hI : #I < #X)
    (hS : ∀ b : X, #{F : Set X // F ⊆ Iio b ∧ #F < Order.succ ℵ₀} < #X)
    (hr : ∀ S, G.IsClique S → #S < #X) (hb : ¬ Has Gᶜ ((Order.succ (ℵ₀ : Cardinal.{u})).ord + 2) univ)
    (hIc : ∀ i : I, (Iic i).Countable) (hIX : ∀ β : X, ∃ ν : X → I, InjOn ν (Iio β))
    (he : Function.Injective e) {W : Set X}
    (hcof : ∀ a ∈ W, Order.succ ℵ₀ ≤ Order.cof (Iio a)) (f : I → ℕ) (N : Set ℕ)
    (hNe : N.Nonempty) (hN : ∀ m ∈ N, ¬ {i | m ≤ f i}.Countable)
    (hP : ∀ i, PK G e W (Rk (f i))) : PK G e W (Kf f N) := by
  intro T hTW hT
  by_contra hcon
  push Not at hcon
  obtain ⟨T', hT'T, hT', hc⟩ := build hX hI hS hIc hIX he hcof hP hTW hT
  have : Nonempty (Blk X I) := ⟨.pt hT.nonempty.some⟩
  choose! c hcR hcG using hc
  refine star hX hS hr hb hT' (fun a ha => hcof a (hTW (hT'T ha))) (fun β => .node β univ (c β))
    (fun β hβ => ⟨hcG β hβ, rfl⟩)
    (fun β S => ∀ m ∈ N, ¬ {i | m ≤ f i ∧ Pos (c β i) S}.Countable) ?_ ?_ ?_
  · intro β hβ m hm h
    exact hN m hm (cm h fun i hi => ⟨hi, (hcR β hβ i).pos⟩)
  · intro β hβ S φ hP hφ
    obtain ⟨m, hm⟩ := hNe
    by_contra! h'
    refine hP m hm (cm (I := I) hφ fun i hi => ⟨mem_univ _, fun h => ?_⟩)
    obtain ⟨w, hw, hw'⟩ := hi.2.exists h
    exact h' w hw hw'
  · intro β hβ S hPS hst
    have hm : ∀ δ ∈ {δ | δ ∈ T' ∧ β < δ ∧ ¬ ∀ m ∈ N,
        ¬ {i | m ≤ f i ∧ Pos (c β i) fun w => S w ∧ B G w δ}.Countable},
        ∃ m ∈ N, {i | m ≤ f i ∧ Pos (c β i) fun w => S w ∧ B G w δ}.Countable := fun δ hδ => by
      have := hδ.2.2; push Not at this; exact this
    choose! m hmN hm using hm
    obtain ⟨⟨m₀⟩, hm₀⟩ := exists_stationary_fibre hX hst (B := ULift.{u} ℕ)
      (by simpa using hX) fun δ => ⟨m δ⟩
    have hgood : Good G e (.node β {i | m₀ ≤ f i ∧ Pos (c β i) S} fun i => res S (c β i)) :=
      (hcG β hβ).sub G e (subset_univ _) fun i _ =>
        ⟨((hcG β hβ).1 i trivial).res G e S, res_RO _ _, gd_res _ _⟩
    refine hcon _ hgood ⟨β, _, _, rfl, fun i hi => (hcR β hβ i).res hi.2, fun m' hm' h => ?_⟩
      (hT'T hβ) (hm₀.mono fun δ hδ => ⟨hT'T hδ.1.1, ?_⟩)
    · obtain ⟨δ, hδ⟩ := hm₀.nonempty
      have h0 : m₀ ∈ N := by
        have := hmN δ hδ.1
        rwa [show m δ = m₀ from congrArg ULift.down hδ.2] at this
      have h1 : max m₀ m' ∈ N := by rcases max_choice m₀ m' with h | h <;> rw [h] <;> assumption
      exact hPS _ h1 (cm h fun i hi => ⟨⟨(le_max_left _ _).trans hi.1, hi.2⟩,
        (le_max_right _ _).trans hi.1⟩)
    · have h0 := hm δ hδ.1
      rw [show m δ = m₀ from congrArg ULift.down hδ.2] at h0
      refine cm (I := I) h0 fun i hi => ⟨hi.1.1, fun h => hi.2 (al_res hi.1.2 ?_)⟩
      have hlt := ((hcG β hβ).1 i trivial).lt G e
        ((((hcG β hβ).2.1 i trivial).1).trans hδ.1.2.1)
      exact (h.and hlt).mono fun w hw hSw =>
        (R_or_B G hw.2).resolve_right fun hB => hw.1 ⟨hSw, hB⟩

theorem pk_zero (hX : ℵ₀ < #X) (hκX : Order.succ ℵ₀ < #X)
    (hb : ¬ Has Gᶜ ((Order.succ (ℵ₀ : Cardinal.{u})).ord + 2) univ) (W : Set X) :
    PK G e W (Rk 0) := by
  intro T hTW hT
  by_contra hcon
  push Not at hcon
  have hcon' : ∀ x ∈ T, ¬ IsStationary {t | t ∈ T ∧ R G x t} := fun x hx =>
    hcon (.pt x) trivial ⟨x, rfl⟩ hx
  have h1 : IsStationary {t | t ∈ T ∧ ∀ x < t, x ∈ T → ¬ R G x t} := by
    refine stat_split hX hT fun h => ?_
    obtain ⟨x, hx⟩ := press (Q := fun x t => x ∈ T ∧ R G x t) hX h fun t ht => by
      have := ht.2; push Not at this
      obtain ⟨x, h1, h2, h3⟩ := this
      exact ⟨x, h1, h2, h3⟩
    obtain ⟨t, ht⟩ := hx.nonempty
    exact hcon' x ht.2.1 (hx.mono fun s hs => ⟨hs.1.1, hs.2.2⟩)
  refine hb (Has.of_le (subset_univ _) (S := {t | t ∈ T ∧ ∀ x < t, x ∈ T → ¬ R G x t}) ?_ ?_)
  · intro x hx y hy hxy
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ((R_or_B G h).resolve_left (hy.2 x h hx.1)).2
    · exact ((R_or_B G h).resolve_left (hx.2 y h hy.1)).2.symm
  · refine (show (Order.succ (ℵ₀ : Cardinal.{u})).ord + 2 < (#X).ord from lt_ord.2 ?_).le.trans
      (ord_le.2 (by rw [tp, card_type]; exact mk_of_isStationary h1))
    rw [card_add, card_ord]
    exact add_lt_of_lt hX.le hκX (by
      rw [show (2 : Ordinal.{u}).card = 2 from card_ofNat 2]
      exact (natCast_lt_aleph0 (n := 2)).trans hX)

end BHT

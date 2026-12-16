module

public import HartshorneC.PinchGeoJetRecursion
public import HartshorneC.PinchGeoWeightPattern
public import HartshorneC.PinchWeightedJetsAlgebra

@[expose] public noncomputable section

open Set TopologicalSpace

namespace HartshorneC.PinchWeightedJets

variable {p : ℕ} {X : Type} [TopologicalSpace X] {κ V : X → Type}
    [∀ x, Field (κ x)] [∀ x, AddCommGroup (V x)] [∀ x, Module (κ x) (V x)]
    (P : PinchWeightedJets p X κ V)

/-- The interpolation and closedness properties needed to shorten a finite
family of homogeneous forms. -/
structure ShorteningInputs : Prop where
  closedWeight : ∀ {d} (a : P.Weight d), IsClosed {x | P.value a x = 0}
  closedRank : ∀ {n} (g : Fin n → P.WeightedForm) r,
    IsClosed {x | Module.finrank (κ x) (P.span g x) ≤ r}
  interpolate : ∀ (T : Finset X), (∀ x ∈ T, IsClosed ({x} : Set X)) →
    ∃ B, ∀ d ≥ B, ∀ c : X → Prop, ∃ a : P.Weight d,
      ∀ x ∈ T, (P.value a x = 0 ↔ c x)
  vanishAndAvoid : ∀ (D : Set X), IsClosed D →
    ∀ (T : Finset X), (∀ x ∈ T, IsClosed ({x} : Set X) ∧ x ∉ D) →
    ∃ B, ∀ d ≥ B, ∃ a : P.Weight d,
      (∀ x ∈ D, P.value a x = 0) ∧ ∀ x ∈ T, P.value a x ≠ 0

/-- Two weights aligned so their products with the two forms can be added. -/
structure Replacement (u v : P.WeightedForm) where
  dl : ℕ
  dr : ℕ
  left : P.Weight dl
  right : P.Weight dr
  align : v.1 + dr = u.1 + dl

variable {P}

def Replacement.form {u v : P.WeightedForm} (a : P.Replacement u v) : P.WeightedForm :=
  ⟨u.1 + a.dl, P.formAdd (P.powSmul a.left u.2) (a.align ▸ P.powSmul a.right v.2)⟩

theorem Replacement.jet {u v : P.WeightedForm} (a : P.Replacement u v) (x : X) :
    P.jetAt a.form x = P.value a.left x ^ p • P.jetAt u x +
      P.value a.right x ^ p • P.jetAt v x := by
  simp only [Replacement.form, jetAt, P.jet_formAdd, P.jet_powSmul, P.jet_regrade]

def Replacement.zeros {u v : P.WeightedForm} (a : P.Replacement u v) : Set X × Set X :=
  ({x | P.value a.left x = 0}, {x | P.value a.right x = 0})

private theorem closedZeros (Q : P.ShorteningInputs) {n : ℕ}
    {g : Fin n → P.WeightedForm} {v : P.WeightedForm} (a : ∀ i, P.Replacement (g i) v) :
    ∀ w ∈ List.ofFn (fun i => (a i).zeros), IsClosed w.1 ∧ IsClosed w.2 := by
  intro w hw
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
  exact ⟨Q.closedWeight _, Q.closedWeight _⟩

private theorem exists_replacements
    [NoetherianSpace X] [QuasiSober X] [JacobsonSpace X]
    (Q : P.ShorteningInputs) {J : Type} [Fintype J] (D U : J → Set X) (b : J → ℕ)
    (hD : ∀ j, IsClosed (D j)) (hU : ∀ j, IsOpen (U j))
    (hbound : ∀ j, PinchChainBound (D j ∩ U j) (b j))
    (T₀ : Finset X) (hT₀ : ∀ x ∈ T₀, IsClosed ({x} : Set X))
    (v : P.WeightedForm) (n : ℕ) (g : Fin n → P.WeightedForm) (missing : Fin n → X → Prop) :
    ∃ a : ∀ i, P.Replacement (g i) v,
      (∀ i x, x ∈ T₀ → P.value (a i).left x ≠ 0) ∧
      (∀ i x, x ∈ T₀ → (P.value (a i).right x = 0 ↔ missing i x)) ∧
      ∀ j, PinchWeightPattern (U j) (D j) (b j) (List.ofFn (fun i => (a i).zeros)) := by
  classical
  induction n with
  | zero =>
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun j => by simpa [PinchWeightPattern] using hbound j⟩
  | succ n ih =>
    let u := g (Fin.last n)
    obtain ⟨a, ha, ha', hpat⟩ := ih (g ∘ Fin.castSucc) (missing ∘ Fin.castSucc)
    let ws := List.ofFn (fun i => (a i).zeros)
    have htest (j : J) := pinch_exists_pair_pattern_tests
      (hD j) (hU j) (b j) ws (closedZeros Q a) (hpat j)
    choose Tf hTf using htest
    let T₁ := Finset.univ.biUnion Tf ∪ T₀
    have hT₁ (x : X) (hx : x ∈ T₁) : IsClosed ({x} : Set X) := by
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
        exact (hTf j).1 x hj
      · exact hT₀ x hx
    obtain ⟨Bf, hBf⟩ := Q.interpolate T₁ hT₁
    let df := Bf + 1
    obtain ⟨f, hf⟩ := hBf df (Nat.le_succ _) (fun _ => False)
    have hfn (x : X) (hx : x ∈ T₁) : P.value f x ≠ 0 := (hf x hx).not.mpr not_false
    let F := {x | P.value f x = 0}
    have hfavoid (j : J) (x : X) (hx : x ∈ Tf j) : x ∉ F :=
      hfn x (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩))
    have htest' (j : J) := (hTf j).2 F (Q.closedWeight f) (hfavoid j)
    choose Th hTh using htest'
    let T₂ := Finset.univ.biUnion Th ∪ T₀
    have hT₂ (x : X) (hx : x ∈ T₂) : IsClosed ({x} : Set X) := by
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
        exact ((hTh j).1 x hj).2
      · exact hT₀ x hx
    obtain ⟨Bh, hBh⟩ := Q.interpolate T₂ hT₂
    let e := Bh + v.1 + 1
    let f' := P.weightPow f e
    let dr := u.1 + df * e - v.1
    have he : 0 < e := by dsimp [e]; omega
    have hlarge : Bh + v.1 ≤ u.1 + df * e := by
      have hh := Nat.le_mul_of_pos_left e (show 0 < df by dsimp [df]; omega)
      have hbase : Bh + v.1 ≤ e := by dsimp [e]; omega
      exact hbase.trans (hh.trans (Nat.le_add_left _ _))
    obtain ⟨h, hh⟩ := hBh dr (by dsimp [dr]; omega)
      (fun x => x ∈ T₀ ∧ missing (Fin.last n) x)
    let H := {x | P.value h x = 0}
    have hhavoid (j : J) (x : X) (hx : x ∈ Th j) : x ∉ H := by
      have hfzero : x ∈ F := ((hTh j).1 x hx).1
      have hxT : x ∉ T₀ := fun hxT => hfn x (Finset.mem_union_right _ hxT) hfzero
      exact fun hz => hxT ((hh x (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩))).mp hz).1
    let z : P.Replacement u v := ⟨df * e, dr, f', h, by dsimp [dr]; omega⟩
    have hz : z.zeros = (F, H) := by
      refine Prod.ext ?_ rfl
      ext x
      change P.value (P.weightPow f e) x = 0 ↔ P.value f x = 0
      rw [P.value_weightPow]
      exact pow_eq_zero_iff he.ne'
    let a' : ∀ i, P.Replacement (g i) v :=
      Fin.snoc (α := fun i => P.Replacement (g i) v) a z
    have hlast : a' (Fin.last n) = z := Fin.snoc_last (α := fun i => P.Replacement (g i) v) z a
    have hcast (i : Fin n) : a' i.castSucc = a i := Fin.snoc_castSucc (α := fun i => P.Replacement (g i) v) z a i
    refine ⟨a', ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · intro x hx
        have hval := congrArg (fun t : P.Replacement (g (Fin.last n)) v => P.value t.left x) hlast
        exact fun h => pow_ne_zero e (hfn x (Finset.mem_union_right _ hx))
          ((P.value_weightPow f e x).symm.trans (hval.symm.trans h))
      · intro x hx
        have hval := congrArg (fun t : P.Replacement (g i.castSucc) v => P.value t.left x) (hcast i)
        exact fun h => ha i x hx (hval.symm.trans h)
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · intro x hx
        have hval := congrArg (fun t : P.Replacement (g (Fin.last n)) v => P.value t.right x) hlast
        exact (Iff.of_eq (congrArg (· = 0) hval)).trans (by
          simpa [hx] using hh x (Finset.mem_union_right _ hx))
      · intro x hx
        have hval := congrArg (fun t : P.Replacement (g i.castSucc) v => P.value t.right x) (hcast i)
        exact (Iff.of_eq (congrArg (· = 0) hval)).trans (ha' i x hx)
    · intro j
      have hlist : List.ofFn (fun i => (a' i).zeros) = ws ++ [(F, H)] := by
        rw [List.ofFn_succ_last]
        simp only [hlast, hcast, hz, ws]
      rw [hlist]
      exact (hTh j).2 H (Q.closedWeight h) (hhavoid j)

attribute [local instance] Classical.propDecidable in
omit [TopologicalSpace X] in
private theorem weightLoss_eq {n : ℕ} (zs : Fin n → Set X × Set X) (x : X) :
    pinchWeightLoss x (List.ofFn zs) =
      (Finset.univ.filter fun i => x ∈ (zs i).1).card +
      (Finset.univ.filter fun i => x ∈ (zs i).1 ∧ x ∈ (zs i).2).card := by
  classical
  rw [pinchWeightLoss, List.map_ofFn, List.sum_ofFn, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h₁ : x ∈ (zs i).1 <;> by_cases h₂ : x ∈ (zs i).2 <;>
    simp [h₁, h₂]

omit [TopologicalSpace X] in
private theorem span_last {n : ℕ} (g : Fin (n + 1) → P.WeightedForm) (x : X) :
    P.span g x = Submodule.span (κ x)
      (insert (P.jetAt (g (Fin.last n)) x) (Set.range fun i : Fin n => P.jetAt (g i.castSucc) x)) := by
  unfold span
  apply congrArg (Submodule.span (κ x))
  ext w
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.lastCases with
    | last => exact Or.inl rfl
    | cast j => exact Or.inr (mem_range_self j)
  · rintro (rfl | ⟨i, rfl⟩)
    · exact mem_range_self (Fin.last n)
    · exact mem_range_self i.castSucc

set_option maxHeartbeats 800000 in
/-- The projective shortening step follows from finite interpolation of
weight zeros, closedness of the rank loci, and ample separation of closed
loci from prescribed closed points. -/
theorem shortening_of_inputs [NoetherianSpace X] [QuasiSober X] [JacobsonSpace X]
    [∀ x, FiniteDimensional (κ x) (V x)] (hp : p ≠ 0) (Q : P.ShorteningInputs) :
    P.Shortening := by
  classical
  intro n g S hS hRank m hm
  let v := g (Fin.last n)
  let u (i : Fin n) := g i.castSucc
  let rank (x : X) := Module.finrank (κ x) (P.span g x)
  let D (j : Fin (n + 2)) : Set X := S ∩ {x | rank x ≤ j.val}
  let U (j : Fin (n + 2)) : Set X := if j.val = 0 then univ else {x | rank x ≤ j.val - 1}ᶜ
  have hD (j : Fin (n + 2)) : IsClosed (D j) := hS.inter (Q.closedRank g _)
  have hU (j : Fin (n + 2)) : IsOpen (U j) := by
    unfold U
    split
    · exact isOpen_univ
    · exact (Q.closedRank g _).isOpen_compl
  have hstratum (j : Fin (n + 2)) (x : X) :
      x ∈ D j ∩ U j ↔ x ∈ S ∧ rank x = j.val := by
    by_cases hj : j.val = 0
    · have hU₀ : U j = univ := ite_eq_left hj
      rw [hU₀, inter_univ]
      change (x ∈ S ∧ rank x ≤ j.val) ↔ x ∈ S ∧ rank x = j.val
      exact and_congr_right fun _ => ⟨fun h => Nat.le_antisymm h (hj.symm ▸ Nat.zero_le _), Eq.le⟩
    · have hU₀ : U j = {x | rank x ≤ j.val - 1}ᶜ := ite_eq_right hj
      rw [hU₀]
      change ((x ∈ S ∧ rank x ≤ j.val) ∧ ¬ rank x ≤ j.val - 1) ↔ x ∈ S ∧ rank x = j.val
      constructor
      · rintro ⟨⟨hs, hle⟩, hgt⟩
        exact ⟨hs, by omega⟩
      · rintro ⟨hs, he⟩
        exact ⟨⟨hs, he.le⟩, by omega⟩
  have hrankAll (x : X) : rank x ≤ n + 1 := by
    let family (i : Fin (n + 1)) := P.jetAt (g i) x
    have hh := finrank_span_le_card (R := κ x) (Set.range family)
    refine hh.trans ?_
    rw [Set.toFinset_card]
    simpa only [Fintype.card_fin] using Fintype.card_range_le family
  have hb (j : Fin (n + 2)) : PinchChainBound (D j ∩ U j) j.val :=
    (hRank j.val).mono fun x hx => (hstratum j x).mp hx
  have htest (j : Fin (n + 2)) := pinch_exists_component_cut_sub (hD j) (hU j) (hb j)
  choose T hT using htest
  let T₀ := Finset.univ.biUnion T
  have hT₀ (x : X) (hx : x ∈ T₀) : IsClosed ({x} : Set X) := by
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
    exact ((hT j).1 x hj).2
  have lex (x : X) (hx : rank x ≤ n) :
      ∃ mask : Fin n → κ x, ∀ A B : Fin n → κ x,
        (∀ i, A i ≠ 0) → (∀ i, B i = 0 ↔ mask i = 0) →
        Submodule.span (κ x)
          (Set.range (shortened (fun i => P.jetAt (u i) x) (P.jetAt v x) A B)) = P.span g x := by
    change Module.finrank (κ x) (P.span g x) ≤ n at hx
    rw [span_last (P := P) g x] at hx ⊢
    obtain ⟨B, -, -, hB⟩ :=
      exists_shortened_support (fun i => P.jetAt (u i) x) (P.jetAt v x) hx
    exact ⟨B, hB⟩
  let mask (x : X) : Fin n → κ x := if h : rank x ≤ n then (lex x h).choose else 0
  obtain ⟨a, ha, ha', hpat⟩ := exists_replacements Q D U Fin.val hD hU hb T₀ hT₀ v n u
    (fun i x => mask x i = 0)
  let g' (i : Fin n) := (a i).form
  let A (x : X) (i : Fin n) := P.value (a i).left x ^ p
  let B (x : X) (i : Fin n) := P.value (a i).right x ^ p
  let rank' (x : X) := Module.finrank (κ x) (P.span g' x)
  let zeros (x : X) := Finset.univ.filter (fun i => A x i = 0)
  let double (x : X) := Finset.univ.filter (fun i => A x i = 0 ∧ B x i = 0)
  have hform (x : X) : P.span g' x =
      Submodule.span (κ x)
        (Set.range (shortened (fun i => P.jetAt (u i) x) (P.jetAt v x) (A x) (B x))) := by
    simp only [span, g', Replacement.jet, A, B]
  have hspan (x : X) : P.span g' x ≤ P.span g x := by
    rw [hform, span_last (P := P)]
    exact shortened_span_le _ _ _ _
  have hpreserve (x : X) (hx : x ∈ T₀) (hr : rank x ≤ n) : rank' x = rank x := by
    have h := (lex x hr).choose_spec (A x) (B x)
      (fun i => pow_ne_zero p (ha i x hx)) fun i => by
        simpa [B, pow_eq_zero_iff hp, mask, hr] using ha' i x hx
    change Module.finrank (κ x) (P.span g' x) = Module.finrank (κ x) (P.span g x)
    rw [hform, h]
  let full : Fin (n + 2) := Fin.last (n + 1)
  let E : Set X := {x | rank x ≤ n} ∪ ⋃ i, (a i).zeros.1
  have hE : IsClosed E :=
    (Q.closedRank g n).union (isClosed_iUnion_of_finite fun i => Q.closedWeight (a i).left)
  have hfull (x : X) (hx : x ∈ T full) : IsClosed ({x} : Set X) ∧ x ∉ E := by
    have hxT : x ∈ T₀ := Finset.mem_biUnion.mpr ⟨full, Finset.mem_univ _, hx⟩
    have hEq : rank x = n + 1 := ((hstratum full x).mp ((hT full).1 x hx).1).2
    refine ⟨hT₀ x hxT, ?_⟩
    rintro (hl | hr)
    · change rank x ≤ n at hl
      omega
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hr
      exact ha i x hxT hi
  obtain ⟨L, hL⟩ := Q.vanishAndAvoid E hE (T full) hfull
  let k := L + 1
  have hdeg : L ≤ m * k + 1 := by
    have hmk := Nat.le_mul_of_pos_left k hm
    have hLk : L ≤ k := by dsimp [k]; omega
    exact hLk.trans (hmk.trans (Nat.le_succ _))
  obtain ⟨c, hc, hc'⟩ := hL _ hdeg
  let C := {x | P.value c x = 0}
  have hC : IsClosed C := Q.closedWeight c
  have hloss (x : X) : rank x ≤ rank' x + (zeros x).card +
      (if P.jetAt v x ∈ P.span g' x then 0 else 1) := by
    dsimp [rank, rank', zeros]
    rw [hform, span_last (P := P)]
    exact finrank_original_le_shortened_add _ _ _ _
  have hlossDouble (x : X) (hz : (zeros x).Nonempty) :
      rank x ≤ rank' x + (zeros x).card + (double x).card := by
    have h := hloss x
    by_cases hv : P.jetAt v x ∈ P.span g' x
    · simp only [ite_eq_left hv] at h
      omega
    · obtain ⟨i, hi⟩ := hz
      have hAi : A x i = 0 := (Finset.mem_filter.mp hi).2
      have hBi : B x i = 0 := by
        by_contra hn
        exact hv (hform x ▸ discarded_mem_shortened_span _ _ _ _ i hAi hn)
      have hd : (double x).Nonempty :=
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAi, hBi⟩⟩
      have hd' := Finset.card_pos.mpr hd
      simp only [ite_eq_right hv] at h
      omega
  refine ⟨k, c, v, g', hS.inter hC, ?_, hspan, ?_, ?_⟩
  · intro r x hx t ht
    obtain ⟨⟨hxS, hxC⟩, hr⟩ := hx
    change rank' x = r at hr
    let j : Fin (n + 2) := ⟨rank x, Nat.lt_succ_of_le (hrankAll x)⟩
    have hxj : x ∈ D j ∩ U j := (hstratum j x).mpr ⟨hxS, rfl⟩
    by_cases hz : (zeros x).Nonempty
    · have h := (hpat j).bound_at hxj t ht
      have hLoss : pinchWeightLoss x (List.ofFn fun i => (a i).zeros) =
          (zeros x).card + (double x).card := by
        rw [weightLoss_eq]
        congr 1
        · apply congrArg Finset.card
          ext i
          constructor
          · intro hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (pow_eq_zero_iff hp).mpr (Finset.mem_filter.mp hi).2⟩
          · intro hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (pow_eq_zero_iff hp).mp (Finset.mem_filter.mp hi).2⟩
        · apply congrArg Finset.card
          ext i
          constructor
          · intro hi
            have hh := (Finset.mem_filter.mp hi).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (pow_eq_zero_iff hp).mpr hh.1, (pow_eq_zero_iff hp).mpr hh.2⟩
          · intro hi
            have hh := (Finset.mem_filter.mp hi).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (pow_eq_zero_iff hp).mp hh.1, (pow_eq_zero_iff hp).mp hh.2⟩
      rw [hLoss] at h
      have hh := hlossDouble x hz
      change t.length < rank x - ((zeros x).card + (double x).card) at h
      omega
    · by_cases hlt : rank' x < rank x
      · have hmax := hloss x
        rw [Finset.not_nonempty_iff_eq_empty.mp hz, Finset.card_empty] at hmax
        have hend : r + 1 = rank x := by
          split at hmax <;> omega
        have hf : rank x = n + 1 ∨ rank x ≤ n := by have := hrankAll x; omega
        rcases hf with hfullx | hlow
        · have hj : j = full := Fin.ext hfullx
          have hcut := (hT full).2 C hC hc'
          have hh := hcut x ⟨hxC, hj ▸ hxj⟩ t ht
          change t.length < n + 1 - 1 at hh
          omega
        · let L' : Set X := {y | rank' y ≤ rank x - 1}
          have hL' : IsClosed L' := Q.closedRank g' _
          have haven (y : X) (hy : y ∈ T j) : y ∉ L' := by
            have hyT : y ∈ T₀ := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hy⟩
            have hre : rank y = rank x := ((hstratum j y).mp ((hT j).1 y hy).1).2
            have hpr := hpreserve y hyT (hre.symm ▸ hlow)
            intro hyle
            change rank' y ≤ rank x - 1 at hyle
            omega
          have hh := (hT j).2 L' hL' haven x ⟨show x ∈ L' by
            change rank' x ≤ rank x - 1
            omega, hxj⟩ t ht
          change t.length < rank x - 1 at hh
          omega
      · exact (hRank (rank x) x ⟨hxS, rfl⟩ t ht).trans_le (by omega)
  · intro x
    exact Submodule.subset_span (mem_range_self (Fin.last n))
  · intro x _ hcx
    have hxE : x ∉ E := fun hx => hcx (hc x hx)
    have hmax : rank x = n + 1 := by
      have hgt : ¬ rank x ≤ n := fun h => hxE (Or.inl h)
      have := hrankAll x
      omega
    have hAn (i : Fin n) : A x i ≠ 0 := by
      intro hi
      have hz := (pow_eq_zero_iff hp).mp hi
      exact hxE (Or.inr (Set.mem_iUnion.mpr ⟨i, hz⟩))
    rw [hform]
    have hr : Module.finrank (κ x)
        (Submodule.span (κ x) (insert (P.jetAt v x)
          (range fun i => P.jetAt (u i) x))) = n + 1 := by
      rwa [show Submodule.span (κ x) (insert (P.jetAt v x)
        (range fun i => P.jetAt (u i) x)) = P.span g x from (span_last (P := P) g x).symm]
    exact (finrank_shortened_of_full_rank _ _ _ _ hAn hr).2

#print axioms shortening_of_inputs

end HartshorneC.PinchWeightedJets

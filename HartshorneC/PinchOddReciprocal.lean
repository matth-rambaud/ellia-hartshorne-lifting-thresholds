module

public import HartshorneC.OddPencilChart

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HartshorneC.OddSplit

set_option backward.isDefEq.respectTransparency false

private theorem lineMap_appTop {X S : Scheme} (f : X ⟶ S) (a : Γ(X, ⊤)) (j : Fin 1) :
    (lineMap f a).appTop (AffineSpace.coord S j) = a :=
  AffineSpace.homOfVector_appTop_coord _ _ _

private theorem comp_lineMap {X Y S : Scheme} (q : X ⟶ Y) (f : Y ⟶ S) (a : Γ(Y, ⊤)) :
    q ≫ lineMap f a = lineMap (q ≫ f) (q.appTop a) :=
  AffineSpace.comp_homOfVector _ _ _

private theorem smoothOfRelativeDimension_of_comp_of_etale {X Y Z : Scheme} (n : ℕ) (f : X ⟶ Y)
    (g : Y ⟶ Z) [SmoothOfRelativeDimension n (f ≫ g)] [Etale g] :
    SmoothOfRelativeDimension n f := by
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := n)
  let gr : X ⟶ pullback (f ≫ g) g := pullback.lift (𝟙 X) f (by simp)
  have hfac : f = gr ≫ pullback.snd _ _ := (pullback.lift_snd _ _ _).symm
  have : IsOpenImmersion gr :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (pullback_lift_diagonal_isPullback f g) inferInstance
  have : SmoothOfRelativeDimension n (pullback.snd (f ≫ g) g) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n)
      (IsPullback.of_hasPullback (f ≫ g) g) inferInstance
  have h := smoothOfRelativeDimension_comp (n := 0) (m := n) gr (pullback.snd (f ≫ g) g)
  rwa [zero_add, ← hfac] at h

/-- Inversion on the unit locus of the affine line preserves relative smoothness. -/
theorem smooth_lineMap_of_reciprocal {X S : Scheme}
    (f : X ⟶ S) (a r : Γ(X, ⊤)) (hr : r * a = 1)
    [SmoothOfRelativeDimension 1 (lineMap f a)] :
    SmoothOfRelativeDimension 1 (lineMap f r) := by
  let L := line S
  let π : L ⟶ S := L ↘ S
  let c : Γ(L, ⊤) := AffineSpace.coord S (0 : Fin 1)
  let D : L.Opens := L.basicOpen c
  let B : Γ(D.toScheme, ⊤) := D.ι.appTop c
  let d := D.ι ≫ π
  have hB : IsUnit B := by
    have he : D.toScheme.basicOpen (D.ι.appTop c) = ⊤ := by
      rw [← Scheme.preimage_basicOpen_top, D.ι_preimage_self]
    refine D.toScheme.toRingedSpace.isUnit_of_isUnit_germ ⊤ _ fun x hx => ?_
    exact (Scheme.mem_basicOpen D.toScheme _ x hx).1 (by rw [he]; trivial)
  let I : Γ(D.toScheme, ⊤) := ↑(hB.unit⁻¹)
  have hBI : B * I = 1 := hB.unit.mul_inv
  have hI : IsUnit I := (hB.unit⁻¹).isUnit
  have liftFactor {Y : Scheme} (g : Y ⟶ S) (e : Γ(Y, ⊤)) (he : IsUnit e) :
      Set.range (lineMap g e) ⊆ Set.range D.ι := by
    rw [Scheme.Opens.range_ι]
    have hpre : lineMap g e ⁻¹ᵁ D = ⊤ := by
      change lineMap g e ⁻¹ᵁ L.basicOpen c = ⊤
      rw [Scheme.preimage_basicOpen_top, show (lineMap g e).appTop c = e from lineMap_appTop _ _ _,
        Scheme.basicOpen_of_isUnit _ he]
    rintro z ⟨y, rfl⟩
    change y ∈ lineMap g e ⁻¹ᵁ D
    rw [hpre]
    trivial
  have liftData {Y : Scheme} {q : Y ⟶ D.toScheme} {g : Y ⟶ S} {e : Γ(Y, ⊤)}
      (h : q ≫ D.ι = lineMap g e) : q ≫ d = g ∧ q.appTop B = e := by
    constructor
    · change q ≫ D.ι ≫ π = g
      rw [← Category.assoc, h, lineMap_over]
    · change q.appTop (D.ι.appTop c) = e
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, h]
      exact lineMap_appTop _ _ _
  let inv := IsOpenImmersion.lift D.ι (lineMap d I) (liftFactor _ _ hI)
  have hinv : inv ≫ D.ι = lineMap d I := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨hinv₁, hinv₂⟩ := liftData hinv
  have hinv₃ : inv.appTop I = B := by
    have hh := congrArg inv.appTop.hom hBI
    rw [map_mul, map_one] at hh
    change inv.appTop B * inv.appTop I = 1 at hh
    rw [hinv₂] at hh
    exact hI.mul_left_cancel (hh.trans ((mul_comm I B).trans hBI).symm)
  have hid : lineMap π c = 𝟙 L := by
    apply AffineSpace.hom_ext
    · rw [lineMap_over, Category.id_comp]
    · intro j
      have hj : j = 0 := Subsingleton.elim _ _
      rw [hj, Scheme.Hom.id_appTop, CommRingCat.id_apply, lineMap_appTop]
  have hid' : lineMap d B = D.ι := by
    rw [show lineMap d B = D.ι ≫ lineMap π c from (comp_lineMap _ _ _).symm, hid,
      Category.comp_id]
  have hsq : inv ≫ inv = 𝟙 _ := by
    apply (cancel_mono D.ι).mp
    rw [Category.assoc, hinv, comp_lineMap, hinv₁, hinv₃, hid', Category.id_comp]
  have : IsIso inv := ⟨⟨inv, hsq, hsq⟩⟩
  have ha : IsUnit a := ⟨⟨a, r, (mul_comm a r).trans hr, hr⟩, rfl⟩
  let q := IsOpenImmersion.lift D.ι (lineMap f a) (liftFactor _ _ ha)
  have hq : q ≫ D.ι = lineMap f a := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨hq₁, hq₂⟩ := liftData hq
  have hq₃ : q.appTop I = r := by
    have hh := congrArg q.appTop.hom hBI
    rw [map_mul, map_one] at hh
    change q.appTop B * q.appTop I = 1 at hh
    rw [hq₂] at hh
    exact ha.mul_left_cancel (hh.trans ((mul_comm a r).trans hr).symm)
  have : SmoothOfRelativeDimension 1 (q ≫ D.ι) := hq.symm ▸ inferInstance
  have : SmoothOfRelativeDimension 1 q := smoothOfRelativeDimension_of_comp_of_etale 1 q D.ι
  have hEq : q ≫ (inv ≫ D.ι) = lineMap f r := by
    rw [hinv, comp_lineMap, hq₁, hq₃]
  rw [← hEq]
  simpa using smoothOfRelativeDimension_comp (n := 1) (m := 0) q (inv ≫ D.ι)

#print axioms smooth_lineMap_of_reciprocal

end HartshorneC.OddSplit

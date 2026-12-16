module

public import HartshorneC.OddSplitReduction
public import HartshorneC.OddSplitFactor
public import HartshorneC.OddSplitFlat

/-!
# The conormal section supplied by an ambient closed lift

The affine ideal-intersection identity of the ambient lift makes its
ideal-to-conormal map factor through the special conormal globally.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace HartshorneC.OddSplit

universe u

set_option maxHeartbeats 800000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

variable {X X₀ : Scheme.{u}} (r : X₀ ⟶ X) [IsClosedImmersion r] (J : X.IdealSheafData)

/-- The special closed subscheme maps into its chosen ambient lift. -/
abbrev specialLiftMap : (J.comap r).subscheme ⟶ J.subscheme :=
  Scheme.IdealSheafData.subschemeMap (J.comap r) J r (J.le_map_comap r)

omit [IsClosedImmersion r] in
theorem specialLiftMap_comm :
    (J.comap r).subschemeι ≫ r = specialLiftMap r J ≫ J.subschemeι :=
  (Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _).symm

/-- Restrict an ideal equation of the lift to the conormal of the special
subscheme inside the lifted ambient scheme. -/
def liftIdealConormalMap :
    (J.subschemeι.ker.unitSubmodule.toSheafOfModules : X.Modules) ⟶
      ambientConormal ((J.comap r).subschemeι ≫ r) :=
  let k := (J.comap r).subschemeι ≫ r
  closedConormalQuotient J.subschemeι ≫
    ambientConormalSquareMap k J.subschemeι (specialLiftMap r J) (𝟙 X)
      ((Category.comp_id k).trans (specialLiftMap_comm r J)) ≫
    (Scheme.Modules.pushforwardId X).hom.app (ambientConormal k)

private theorem liftIdealConormalMap_app (U : X.affineOpens) (x : J.subschemeι.ker.ideal U)
    (y : ((J.comap r).subschemeι ≫ r).ker.ideal U) (hy : (y : Γ(X, U.val)) = x) :
    ambientConormalEquiv ((J.comap r).subschemeι ≫ r) U
      (Scheme.Modules.Hom.app (liftIdealConormalMap r J) U.val (idealSection J.subschemeι.ker U x)) =
    (((J.comap r).subschemeι ≫ r).ker.ideal U).toCotangent y := by
  let k := (J.comap r).subschemeι ≫ r
  exact ambientConormalSquareMap_toCotangent k J.subschemeι (specialLiftMap r J) (𝟙 X)
    ((Category.comp_id k).trans (specialLiftMap_comm r J)) U U.property x y hy

local instance ambientChartAlgebra (U : X.Opens) :
    Algebra Γ(X, U) Γ(X₀, r ⁻¹ᵁ U) := (r.app U).hom.toAlgebra

/-- The ideal-intersection identity on the affine charts of an ambient
closed lift gives a global section of the native conormal reduction. -/
theorem exists_conormalReduction_section_of_intersection
    (hflat : ∀ U : X.affineOpens, J.ideal U ⊓ RingHom.ker (r.app U.val).hom =
      J.ideal U * RingHom.ker (r.app U.val).hom) :
    ∃ σ : specialConormal r (J.comap r) ⟶ ambientConormal ((J.comap r).subschemeι ≫ r),
      σ ≫ conormalReduction r (J.comap r) = 𝟙 _ := by
  let D := J.comap r
  let K := (D.subschemeι ≫ r).ker
  let v := liftIdealConormalMap r J
  let ρ := conormalReduction r D
  let u := v ≫ ρ
  suffices h : ∀ U : X.affineOpens,
      Function.Surjective (Scheme.Modules.Hom.app u U.val) ∧
        ∀ x : Γ((J.subschemeι.ker.unitSubmodule.toSheafOfModules : X.Modules), U.val),
          Scheme.Modules.Hom.app u U.val x = 0 → Scheme.Modules.Hom.app v U.val x = 0 by
    obtain ⟨σ, -, hσ⟩ := exists_section_of_affine_factorization u v ρ rfl
      (fun U => (h U).1) (fun U => (h U).2)
    exact ⟨σ, hσ⟩
  intro U
  let q := (r.app U.val).hom
  let I := D.ideal (reductionOpen r U)
  let eN := specialConormalEquiv r D U
  let eQ := ambientConormalEquiv (D.subschemeι ≫ r) U
  have hI : I = (J.ideal U).map q := Stacks.IdealSheaf.ideal_comap_of_isAffineHom J r U
  have hK : K.ideal U = I.comap q := ker_comp_ideal_eq_comap r D U
  have hj : J.subschemeι.ker.ideal U = J.ideal U := by rw [J.ker_subschemeι]
  have hJK : J.subschemeι.ker.ideal U ≤ K.ideal U := by
    rw [hj, hK, hI]
    exact Ideal.le_comap_map
  have hred (x : J.subschemeι.ker.ideal U) : q (x : Γ(X, U.val)) ∈ I := by
    exact (congrArg (fun T : Ideal Γ(X, U.val) => x.val ∈ T) hK).mp (hJK x.property)
  have hu (x : J.subschemeι.ker.ideal U) :
      eN (Scheme.Modules.Hom.app u U.val (idealSection J.subschemeι.ker U x)) =
        I.toCotangent ⟨q x, hred x⟩ := by
    let y : K.ideal U := ⟨x, hJK x.property⟩
    have h := conormalReduction_app r D U
      (Scheme.Modules.Hom.app v U.val (idealSection J.subschemeι.ker U x))
    rw [liftIdealConormalMap_app r J U x y rfl, Ideal.Cotangent.equivOfEq_toCotangent] at h
    exact h.symm
  constructor
  · intro y
    obtain ⟨z, hz⟩ := I.toCotangent_surjective (eN y)
    have hz' : (z : Γ(X₀, r ⁻¹ᵁ U.val)) ∈ (J.ideal U).map q := hI ▸ z.property
    obtain ⟨x, hx, hqx⟩ := (Ideal.mem_map_iff_of_surjective q (r.app_surjective U.val U.property)).mp hz'
    let x' : J.subschemeι.ker.ideal U := ⟨x, by rwa [hj]⟩
    refine ⟨idealSection J.subschemeι.ker U x', eN.injective ?_⟩
    rw [hu, ← hz]
    exact congrArg I.toCotangent (Subtype.ext hqx)
  · intro x hx
    have hmem : (x.val : Γ(X, U.val)) ∈ J.subschemeι.ker.ideal U := by
      simpa only [← Scheme.IdealSheafData.unitSubmodule_obj_affine] using x.property
    let x' : J.subschemeι.ker.ideal U := ⟨x.val, hmem⟩
    have hx' : idealSection J.subschemeι.ker U x' = x := Subtype.ext rfl
    let xJ : J.ideal U := ⟨x.val, hj ▸ hmem⟩
    let xK : K.ideal U := ⟨x.val, hJK hmem⟩
    obtain ⟨s, -, hs⟩ := exists_ambientCotangentSection
      (r.app_surjective U.val U.property) (J.ideal U) (hflat U)
    let eI := Ideal.Cotangent.equivOfEq _ _ hI
    let eK := Ideal.Cotangent.equivOfEq _ _ (hK.trans (congrArg (Ideal.comap q) hI))
    have hu0 := hu x'
    rw [hx', hx, LinearEquiv.map_zero] at hu0
    let z : ((J.ideal U).map q) := ⟨q xJ, Ideal.mem_map_of_mem q xJ.property⟩
    have h0 : ((J.ideal U).map q).toCotangent z = 0 := by
      have h := congrArg eI hu0.symm
      rw [LinearEquiv.map_zero] at h
      change (Ideal.Cotangent.equivOfEq _ _ hI) (I.toCotangent _) = 0 at h
      rw [Ideal.Cotangent.equivOfEq_toCotangent] at h
      exact (congrArg _ (Subtype.ext rfl)).trans h
    have he : s (((J.ideal U).map q).toCotangent z) = eK ((K.ideal U).toCotangent xK) := by
      change _ = (Ideal.Cotangent.equivOfEq _ _ (hK.trans (congrArg (Ideal.comap q) hI)))
        ((K.ideal U).toCotangent xK)
      rw [Ideal.Cotangent.equivOfEq_toCotangent]
      exact (hs xJ).trans (congrArg _ (Subtype.ext rfl))
    apply (eQ.trans eK).injective
    rw [LinearEquiv.map_zero, ← hx', LinearEquiv.trans_apply,
      liftIdealConormalMap_app r J U x' xK rfl, ← he, h0, LinearMap.map_zero]

#print axioms exists_conormalReduction_section_of_intersection

end HartshorneC.OddSplit

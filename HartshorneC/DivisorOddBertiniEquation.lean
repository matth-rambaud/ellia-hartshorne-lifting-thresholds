module

public import HartshorneC.DivisorOddBertiniConnection

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom CategoryTheory Opposite TopologicalSpace
open Stacks.Divisors Stacks.ClosedImmersion Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.ModuleStalk Stacks.Ample Stacks.SheafOfModules.TensorGenerator
open scoped Stacks.ModuleStalk

namespace HartshorneC

universe u

set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- For a reduced finite closed support, prescribe a nowhere-zero section of
the first infinitesimal neighborhood so that each nonzero extension defines
a Cartier divisor whose connection-corrected equation differential vanishes
after pullback to the support. -/
theorem exists_prescribed_cartierEquationDifferential_zero
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (I : X.IdealSheafData)
    [AlgebraicGeometry.IsReduced I.subscheme]
    (hI : (I.support : Set X).Finite) (hclosed : ∀ x ∈ I.support, IsClosed ({x} : Set X))
    (L : X.Modules) [IsInvertibleModule X L] (nabla : ModuleConnection f L) :
    let B := I ^ 2
    ∃ t : Γ((Scheme.Modules.pullback B.subschemeι).obj L, ⊤),
      (∀ y : B.subscheme, y ∈ nonvanishingLocus _ t) ∧
      ∀ s : Γ(L, ⊤), s ≠ 0 → pullbackGlobalSections B.subschemeι L s = t →
        let C := AlgebraicGeometry.zeroScheme X L s
        ∃ (hC : IsEffectiveCartierDivisor C) (e : invertibleSheaf' C ≅ L),
          (Scheme.Modules.pullback I.subschemeι).map
            (@PinchOdd.cartierEquationDifferential _ _ f C hC L _ nabla e.symm) = 0 := by
  let B := I ^ 2
  obtain ⟨U, b, ω, hU, hpr, hdual⟩ := PinchOdd.dualConnectionOfIso_localFrames f L nabla
  let b₀ (y : B.subscheme) :=
    (L.presheaf.germ (U (B.subschemeι y)) (B.subschemeι y) (hU (B.subschemeι y))).hom
      (dualBasisSection L (b (B.subschemeι y)))
  have hb₀ (y : B.subscheme) : IsStalkBasis L (B.subschemeι y) (b₀ y) := by
    obtain ⟨a, ha⟩ := PinchOdd.dualBasisSection_generator (b (B.subschemeι y))
    change IsStalkBasis L (B.subschemeι y)
      ((L.presheaf.germ (U (B.subschemeι y)) (B.subschemeι y) (hU (B.subschemeι y))).hom
        (dualBasisSection L (b (B.subschemeι y))))
    rw [← ha]
    exact isStalkBasis_germ_of_bijective_smul a.val a.property _ (hU _)
  let ω₀ (y : B.subscheme) := residueLocalDifferential f (U (B.subschemeι y))
    (B.subschemeι y) (hU (B.subschemeι y)) (ω (B.subschemeι y))
  obtain ⟨t, hnv, ht⟩ :=
    exists_sections_horizontal_on_square_finite_support f I hI hclosed L b₀ hb₀ ω₀
  refine ⟨t, hnv, fun s hs hst => ?_⟩
  let C := AlgebraicGeometry.zeroScheme X L s
  let s' := sectionsOfTop L s
  have hsreg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s' :=
    isRegularSection_of_eval_top_ne_zero L s' (by rwa [sectionsOfTop_eval_top])
  have hsreg' : IsRegularSection X.sheaf.obj X.ringCatSheaf.property (sectionsOfTop L s) := hsreg
  have hC : IsEffectiveCartierDivisor C := by
    have hc := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X L s').mpr hsreg
    rw [sectionsOfTop_eval_top] at hc
    exact hc
  have : IsEffectiveCartierDivisor C := hC
  have hreg : ∀ V : X.Opens, Function.Injective fun r : Γ(X,V) =>
      r • L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s :=
    by simpa only [s', sectionsOfTop_eval_top] using injective_smul_res_of_isRegularSection L s' hsreg'
  let e := invertibleSheafIsoZeroScheme L s hreg
  let J := idealSheafModule C
  have : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property J :=
    isInvertible_negativeTwist C
  have := isIso_zeroSchemeIdealModuleHom L s hreg
  let q := asIso (zeroSchemeIdealModuleHom L s)
  let d := PinchOdd.cartierEquationDifferential f C L nabla e
  refine ⟨hC, e.symm, ?_⟩
  change (Scheme.Modules.pullback I.subschemeι).map d = 0
  apply pullback_map_eq_zero_of_local_stalk_generators
  intro z
  let x := I.subschemeι z
  have hxI : x ∈ (I.support : Set X) := by
    rw [← I.range_subschemeι]
    exact ⟨z,rfl⟩
  let y : B.subscheme := ⟨x, by
    change x ∈ (B.support : Set X)
    rw [show B.support = I.support from Scheme.IdealSheafData.support_pow I 2 (by decide)]
    exact hxI⟩
  have hy : B.subschemeι y = x := rfl
  let U₀ := U x
  let a := evalAt L (dualBasisCoord L (b x)) (L.presheaf.map (homOfLE le_top).op s)
  have ha : a • dualBasisSection L (b x) = L.presheaf.map (homOfLE le_top).op s :=
    smul_dualBasisSection (b x) _
  have hg : (X.presheaf.germ U₀ x (hU x)).hom a •
      (L.presheaf.germ U₀ x (hU x)).hom (dualBasisSection L (b x)) =
      (L.presheaf.Γgerm x).hom s := by
    rw [← Stacks.ModuleStalk.germ_smul, ha, TopCat.Presheaf.Γgerm_res_apply L.presheaf]
  have hres : residueLocalDifferential f U₀ x (hU x)
      ((universalRelativeDerivation f).d a + a • ω x) = 0 :=
    residueLocalDifferential_connectionForm_eq_zero f _ _ _ _ _ (ht s hst y _ hg)
  let β := q.hom.app U₀ (dualBasisCoord L (b x))
  refine ⟨U₀, hU x, β, ?_, ?_⟩
  · obtain ⟨g,hg⟩ := PinchOdd.dualBasisCoord_generator_mapIso (b x) q
    change IsStalkBasis J x ((J.presheaf.germ U₀ x (hU x)).hom β)
    change g.val = β at hg
    rw [← hg]
    exact isStalkBasis_germ_of_bijective_smul g.val g.property x (hU x)
  · have hβ : (idealSheafι C.subschemeι.toLRSHom.toShHom).val.app (op U₀) β = a :=
      idealSheafSection_zeroSchemeIdealModuleHom L s U₀ (dualBasisCoord L (b x))
    have hconn : (PinchOdd.cartierIdealConnection f C L nabla e).d (op U₀) β =
        connectionTmul f J (op U₀) β (-ω x) := by
      rw [PinchOdd.cartierIdealConnection_eq_dualConnectionOfIso]
      rw [dualIso_invertibleSheafIsoZeroScheme_eq (L := L) s hreg]
      exact hdual q x
    have hdiff : d.val.app (op U₀) β = (universalRelativeDerivation f).d a + a • ω x := by
      change (PinchOdd.cartierEquationDifferential f C L nabla e).val.app (op U₀) β = _
      rw [PinchOdd.cartierEquationDifferential_app, hconn, PinchOdd.idealTensorAction_tmul,
        hβ, smul_neg, sub_neg_eq_add]
    change pullbackStalk I.subschemeι (relativeDifferentials f) z
      (((relativeDifferentials f).presheaf.germ U₀ x (hU x)).hom (d.val.app (op U₀) β)) = 0
    exact (congrArg (fun w => pullbackStalk I.subschemeι (relativeDifferentials f) z
      (((relativeDifferentials f).presheaf.germ U₀ x (hU x)).hom w)) hdiff).trans
      (pullbackStalk_localDifferential_eq_zero_of_residue_zero f I.subschemeι z
        (ker_stalkMap_eq_maximalIdeal_of_reduced_closed_support I hclosed z) U₀ (hU x) _ hres)

#print axioms exists_prescribed_cartierEquationDifferential_zero

end HartshorneC

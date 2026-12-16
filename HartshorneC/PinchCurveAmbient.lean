module

public import HartshorneC.LiftedPair
public import HartshorneC.DivisorCurveRestriction
public import HartshorneC.DivisorVanishingHypersurface
public import HartshorneC.DivisorVanishingProjective
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportClopen
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.GlobalFunctions
public import StacksFrontier.AlgebraicGeometry.ProperGeomConnected.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.Divisors Stacks.ProjectiveCohomology

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A nonempty smooth projective hypersurface defined by a nonzero form in
three-space is integral. Projective cohomology shows that its global
functions are constants. -/
theorem isIntegral_smooth_projectiveHypersurface {k : Type} [Field k] {d : ℕ}
    (q : grading k d) (hq : (q : Poly k) ≠ 0) [Nonempty (projectiveHypersurface q)]
    [Smooth (surfaceMap q)] : IsIntegral (projectiveHypersurface q) := by
  let P := polynomialP3 (.of k)
  let Z := projectiveHypersurface q
  let i := projectiveHypersurfaceι q
  let : HasExt.{0} P.Modules :=
    have := Scheme.Modules.hasDerivedCategory P
    hasExt_of_hasDerivedCategory P.Modules
  let p := Scheme.Modules.unitToPushforwardUnit i
  have : Epi p := Stacks.AlgebraicGeometry.ClosedImmersionTFAE.epi_unitToPushforwardObjUnit_of_isClosedImmersion i
  let E := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have he : E.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel p) inferInstance inferInstance
  let e : E.X₁ ≅ twistingSheaf (grading k) (-(d : ℤ)) := immersionIdealIsoOfForm k 3 d q hq
  have hh : Subsingleton (Ext.{0} P.unitModule E.X₁ 1) :=
    subsingleton_ext_of_iso_target P.unitModule e.symm 1
      (subsingleton_ext_unit_projective_twistingSheaf k 3 (-(d : ℤ)) 1 (by decide) (by decide))
  have hs : Function.Surjective i.appTop.hom := surjective_appTop_of_ext_one_left he hh
  let φ : k →+* Γ(Z, ⊤) := i.appTop.hom.comp (Stacks.ProjectiveSpace.Cohomology.coeffToGlobalSections k 3)
  have hφ : Function.Surjective φ :=
    hs.comp (Stacks.ProjectiveSpace.Cohomology.bijective_coeffToGlobalSections k 3).2
  have : Nontrivial Γ(Z, ⊤) := by
    obtain ⟨x⟩ := ‹Nonempty Z›
    exact (Z.presheaf.germ ⊤ x trivial).hom.domain_nontrivial
  have : ConnectedSpace Z :=
    Stacks.AlgebraicGeometry.ProperGeomConnected.connectedSpace_of_isProper_of_isIdempotentElem
      (surfaceMap q) fun a ha => by
        obtain ⟨b, rfl⟩ := hφ a
        change φ b * φ b = φ b at ha
        have hb : b * b = b := φ.injective ((φ.map_mul b b).trans ha)
        have hz : b * (b - 1) = 0 := by rw [mul_sub, hb, mul_one, sub_self]
        rcases mul_eq_zero.mp hz with hb | hb
        · exact Or.inl (hb ▸ φ.map_zero)
        · exact Or.inr (sub_eq_zero.mp hb ▸ φ.map_one)
  exact Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (surfaceMap q)

#print axioms isIntegral_smooth_projectiveHypersurface

end HartshorneC

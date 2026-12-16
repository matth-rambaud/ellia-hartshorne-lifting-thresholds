module

public import HartshorneC.IncidencePrimeCurveSystem
public import HartshorneC.IncidencePrimeCurveSmooth
public import HartshorneC.FullPrimeCurveSection
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open HartshorneC.Full Stacks.Ample Stacks.Divisors

namespace HartshorneC.PrimeCurveTwist

attribute [local instance] MvPolynomial.gradedAlgebra

set_option maxHeartbeats 800000 in
/-- Over the prime field, arbitrarily high positive twists of any invertible
module on a smooth geometrically integral hypersurface surface admit a
nonzero section with smooth zero scheme. -/
theorem exists_high_smooth_section (p : ℕ) [Fact p.Prime]
    {d : ℕ} (q : grading (ZMod p) d) (_hd : 0 < d) (_hq : (q : Poly (ZMod p)) ≠ 0)
    [Nonempty (projectiveHypersurface q)] [SmoothOfRelativeDimension 2 (surfaceMap q)]
    [GeometricallyIntegral (surfaceMap q)]
    (M : (projectiveHypersurface q).Modules) [IsInvertibleModule (projectiveHypersurface q) M]
    (b : ℕ) : ∃ (n : ℕ) (s : Γ(positiveCartierClass q M n, ⊤)),
      b ≤ n ∧ s ≠ 0 ∧ Smooth ((AlgebraicGeometry.zeroScheme (projectiveHypersurface q)
        (positiveCartierClass q M n) s).subschemeι ≫ surfaceMap q) := by
  let S := projectiveHypersurface q
  have : Smooth (surfaceMap q) := SmoothOfRelativeDimension.smooth 2 (surfaceMap q)
  have : IsIntegral S := GeometricallyIntegral.isIntegral_of_subsingleton (surfaceMap q)
  have : JacobsonSpace S := LocallyOfFiniteType.jacobsonSpace (surfaceMap q)
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian (surfaceMap q)
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace (surfaceMap q)
  have : IsNoetherian S := ⟨⟩
  let E := hasJetCoordinates_of_smooth (surfaceMap q)
  let P := jetSystem q M E
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨m, t, hm, ht⟩ := P.exists_high_form_jet_nonzero hp.ne'
    (smooth_dimension 2 (surfaceMap q)) b
  let n := m * p
  let e : FormModule (Hyperplane q) M n ≅ positiveCartierClass q M n :=
    formModule_iso_embeddedTwist (projectiveHypersurfaceι q) M n
  let s := e.hom.app ⊤ t
  let C (x : S) := JetChart.choose (M := M) (H := Hyperplane q) x
  let z (x : S) : (FormModule (Hyperplane q) M n).presheaf.stalk x :=
    (FormModule (Hyperplane q) M n).presheaf.germ (C x).val.openSet x
      (C x).property (((C x).val.fixed.form (C x).val.ample n).generator)
  let hz (x : S) : IsStalkBasis _ x (z x) :=
    ((C x).val.fixed.form (C x).val.ample n).basis ⟨x, (C x).property⟩
  let w (x : S) := Stacks.ModuleStalk.equivOfIso e x (z x)
  let hw (x : S) : IsStalkBasis _ x (w x) := Frame.isStalkBasis_iso e (hz x)
  have hjet (x : S) : relativeJet (surfaceMap q) x
      ((hw x).coord (((positiveCartierClass q M n).presheaf.Γgerm x).hom s)) ≠ 0 := by
    have hcoord := Frame.stalkCoord_iso e (hz x) t
    change (hw x).coord (((positiveCartierClass q M n).presheaf.Γgerm x).hom s) = _ at hcoord
    rw [hcoord, ← (C x).val.form_germ_eq_coord ⟨x, (C x).property⟩ t]
    change (C x).val.jet (surfaceMap q) ⟨x, (C x).property⟩ t ≠ 0
    intro h
    apply ht x
    change (JetCoordinates.chooseAt E x) ((C x).val.jet (surfaceMap q) ⟨x, (C x).property⟩ t) = 0
    rw [h, map_zero]
  have := positiveCartierClass_isInvertible q M n
  exact ⟨n, s, hm.trans (Nat.le_mul_of_pos_right m hp),
    section_ne_zero_of_jet_ne_zero (surfaceMap q) s w hw hjet,
    smooth_zeroScheme_of_jet_ne_zero (surfaceMap q) s w hw hjet⟩

#print axioms exists_high_smooth_section

end HartshorneC.PrimeCurveTwist

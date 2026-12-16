module

public import HartshorneC.PinchCurveSystem
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniSmoothIrreducibleMember
public import StacksFrontier.AlgebraicGeometry.VeryAmpleFixedTwist.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Divisors Stacks.Bertini Stacks.ProjectiveFromSections Stacks.Ample

namespace HartshorneC

variable {k : Type} [Field k] {X : Scheme}

set_option maxHeartbeats 600000 in
/-- An immersive finite generating family of a line bundle on an integral
proper smooth scheme of dimension at least two supplies a smooth integral
Cartier member of that line bundle. -/
theorem exists_smooth_irreducible_cartier_of_familyImmersion
    [IsAlgClosed k] (p : X ⟶ Spec (.of k)) [Smooth p] [IsProper p] [IsIntegral X]
    (M : X.Modules) [IsInvertibleModule X M]
    (hM : Stacks.VeryAmpleFixedTwist.FamilyImmersion p M)
    (hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim X) :
    ∃ C : X.IdealSheafData, IsEffectiveCartierDivisor C ∧
      Smooth (C.subschemeι ≫ p) ∧ IrreducibleSpace C.subscheme ∧
      Nonempty (invertibleSheaf' C ≅ M) := by
  obtain ⟨n, s, hs, himm⟩ := hM
  let D := curveFamily p s
  have hgen : D.Generates := curveFamily_generates p hs
  have hmov : IsImmersion (toProjectiveSpaceOver s hs p) :=
    himm _ (toProjectiveSpaceOver_fst _ _ _) (fun j => ι_toProjectiveSpaceOver _ _ _ j)
  obtain ⟨v, hv, hsm, hirr⟩ := D.exists_smooth_irreducibleSpace_divisor hgen
    (curveFamily_immersive p hs hmov) hdim
  have : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M :=
    ‹IsInvertibleModule X M›
  let t := sectionsOfTop M (D.sectionOf v)
  have ht : t.eval (op ⊤) ≠ 0 := by
    rw [show t.eval (op ⊤) = D.sectionOf v from sectionsOfTop_eval_top _ _]
    exact hv
  have hreg := isRegularSection_of_eval_top_ne_zero M t ht
  let Z := AlgebraicGeometry.zeroScheme X M (t.eval (op ⊤))
  have hzero : Z = D.divisor v :=
    congrArg (AlgebraicGeometry.zeroScheme X M) (sectionsOfTop_eval_top _ _)
  have hC := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X M t).mpr hreg
  let ez : invertibleSheaf' (D.divisor v) ≅ invertibleSheaf' Z :=
    eqToIso (congrArg invertibleSheaf' hzero.symm)
  exact ⟨D.divisor v, hzero ▸ hC, hsm, hirr,
    ⟨ez ≪≫ (invertibleSheafIsoZeroSchemeOfIsRegularSection M t hreg).symm⟩⟩

#print axioms exists_smooth_irreducible_cartier_of_familyImmersion

end HartshorneC

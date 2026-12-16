module

public import StacksFrontier.AlgebraicGeometry.ConormalSequenceRight.SchemeShortExact
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundleSplitting.KernelLocallyFree
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Pullback
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.DifferentialsLocallyFree
public import StacksFrontier.AlgebraicGeometry.Modules.DualShortExact
public import StacksFrontier.AlgebraicGeometry.Modules.DualFiniteLocallyFree

/-! The tangent and normal coefficients for a smooth immersion are the duals
of its conormal sequence. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.ConormalSequenceRight

namespace HartshorneC.WittCurve

universe u

variable {Z X S : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i] (p : X ⟶ S)
  [Smooth p] [Smooth (i ≫ p)]

private theorem conormalSequence_isFiniteLocallyFree :
    let C := conormalShortComplex i p
    SheafOfModules.IsFiniteLocallyFree.{u, u, u} C.X₁ ∧
      SheafOfModules.IsFiniteLocallyFree.{u, u, u} C.X₂ ∧
      SheafOfModules.IsFiniteLocallyFree.{u, u, u} C.X₃ := by
  let C := conormalShortComplex i p
  have hC : C.ShortExact := conormalShortComplex_shortExact i p inferInstance
  have hg : SheafOfModules.IsFiniteLocallyFree.{u, u, u} C.X₃ :=
    Scheme.Hom.isFiniteLocallyFree_relativeDifferentials (i ≫ p)
  have he : SheafOfModules.IsFiniteLocallyFree.{u, u, u} C.X₂ :=
    SheafOfModules.IsFiniteLocallyFree.pullback_scheme i _
      (Scheme.Hom.isFiniteLocallyFree_relativeDifferentials p)
  let : Mono C.f := hC.mono_f
  let e : kernel C.g ≅ C.X₁ :=
    (hC.exact.fIsKernel.conePointUniqueUpToIso (kernelIsKernel _)).symm
  exact ⟨SheafOfModules.IsFiniteLocallyFree.of_iso e
    (h := Stacks.ProjectiveBundleSplitting.isFiniteLocallyFree_kernel_of_epi C.g hC.epi_g he hg),
    he, hg⟩

/-- Dualize the conormal exact sequence of the actual immersion of smooth
schemes. Its first map is the differential on tangent sheaves. -/
theorem normalSequence_exists :
    ∃ w : dualMap (conormalShortComplex i p).g ≫ dualMap (conormalShortComplex i p).f = 0,
      (ShortComplex.mk (dualMap (conormalShortComplex i p).g)
        (dualMap (conormalShortComplex i p).f) w).ShortExact := by
  let C := conormalShortComplex i p
  have hC : C.ShortExact := conormalShortComplex_shortExact i p inferInstance
  obtain ⟨hf, he, hg⟩ := conormalSequence_isFiniteLocallyFree i p
  exact exists_dualSheaf_shortExact C.f C.g C.zero hC.mono_f hC.epi_g hC.exact hf he hg

/-- The actual tangent-to-normal short complex of a smooth immersion. -/
def normalSequence : ShortComplex Z.Modules :=
  ShortComplex.mk (dualMap (conormalShortComplex i p).g) (dualMap (conormalShortComplex i p).f)
    (Classical.choose (normalSequence_exists i p))

theorem normalSequence_shortExact : (normalSequence i p).ShortExact :=
  Classical.choose_spec (normalSequence_exists i p)

/-- The ambient tangent coefficient sheaf on the immersed scheme is
quasi-coherent. -/
theorem normalSequence_middle_isQuasicoherent : (normalSequence i p).X₂.IsQuasicoherent := by
  let : SheafOfModules.IsFiniteLocallyFree.{u, u, u} (normalSequence i p).X₂ :=
    isFiniteLocallyFree_dualSheaf _ (conormalSequence_isFiniteLocallyFree i p).2.1
  exact Stacks.AlgebraicGeometry.CoherenceCriteria.isQuasicoherent_of_isFiniteLocallyFree _

/-- The normal coefficient sheaf of a smooth immersion is quasi-coherent. -/
theorem normalSequence_last_isQuasicoherent : (normalSequence i p).X₃.IsQuasicoherent := by
  let : SheafOfModules.IsFiniteLocallyFree.{u, u, u} (normalSequence i p).X₃ :=
    isFiniteLocallyFree_dualSheaf _ (conormalSequence_isFiniteLocallyFree i p).1
  exact Stacks.AlgebraicGeometry.CoherenceCriteria.isQuasicoherent_of_isFiniteLocallyFree _

#print axioms normalSequence_shortExact
#print axioms normalSequence_last_isQuasicoherent

end HartshorneC.WittCurve

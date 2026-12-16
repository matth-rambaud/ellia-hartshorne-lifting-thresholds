module

public import HartshorneC.DivisorVanishingFibre
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
public import StacksFrontier.AlgebraicGeometry.ClosedImmersionTFAE.Basic
public import StacksFrontier.AlgebraicGeometry.CoherentOfFiniteType
public import StacksFrontier.AlgebraicGeometry.CoherentSubquotients.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace HartshorneC

universe u v

section Category

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y Z : C}

/-- For composable maps, collect the three kernels in the order of the kernel
and cokernel sequence. -/
def compositeKernelSequence (p : X ⟶ Y) (q : Y ⟶ Z) : ShortComplex C :=
  ShortComplex.mk (kernel.map p (p ≫ q) (𝟙 _) q (by simp))
    (kernel.map (p ≫ q) q p (𝟙 _) (by simp)) (by ext; simp)

/-- An epimorphism makes the three kernels a short exact sequence. -/
theorem compositeKernelSequence_shortExact (p : X ⟶ Y) (q : Y ⟶ Z) [Epi p] :
    (compositeKernelSequence p q).ShortExact := by
  have h := kernelCokernelCompSequence_exact p q
  exact ShortComplex.ShortExact.mk' (h.exact 0)
    (inferInstanceAs (Mono ((kernelCokernelCompSequence p q).map' 0 1)))
    ((h.exact 1).epi_f ((isZero_cokernel_of_epi p).eq_of_tgt _ _))

end Category

/-- The ideal module of a closed subscheme, computed as the kernel of restriction
of the structure sheaf. -/
def immersionIdeal {Z X : Scheme.{u}} (i : Z ⟶ X) : X.Modules :=
  kernel (Scheme.Modules.unitToPushforwardUnit i)

theorem immersionIdeal_isCoherent {Z X : Scheme.{u}} [IsLocallyNoetherian X]
    (i : Z ⟶ X) [IsClosedImmersion i] : (immersionIdeal i).IsCoherent := by
  have hunit : (SheafOfModules.unit X.ringCatSheaf).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_unit
  have hqc : (Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.ClosedImmersionTFAE.isQuasicoherent_idealSheaf i
  let j := SheafOfModules.unitToPushforwardObjUnit
    (RingedSpaceModuleAdjunction.structureSheafHom i.toLRSHom.toShHom)
  have hmono : Mono (Limits.kernel.ι j) := inferInstance
  exact @Stacks.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_mono X _
    (SheafOfModules.unit X.ringCatSheaf) _ hunit hqc (Limits.kernel.ι j) hmono

/-- The short complex of the three ideals determined by two nested closed
immersions. Its middle and right terms have canonical identifications below. -/
def immersionIdealSequence {Y S X : Scheme.{u}} (j : Y ⟶ S) (i : S ⟶ X) :
    ShortComplex X.Modules :=
  compositeKernelSequence (Scheme.Modules.unitToPushforwardUnit i)
    ((Scheme.Modules.pushforward i).map (Scheme.Modules.unitToPushforwardUnit j))

theorem immersionIdealSequence_shortExact {Y S X : Scheme.{u}} (j : Y ⟶ S) (i : S ⟶ X)
    [IsClosedImmersion i] : (immersionIdealSequence j i).ShortExact := by
  have : Epi (Scheme.Modules.unitToPushforwardUnit i) :=
    Stacks.AlgebraicGeometry.ClosedImmersionTFAE.epi_unitToPushforwardObjUnit_of_isClosedImmersion i
  exact compositeKernelSequence_shortExact _ _

def immersionIdealSequence_middleIso {Y S X : Scheme.{u}} (j : Y ⟶ S) (i : S ⟶ X) :
    (immersionIdealSequence j i).X₂ ≅ immersionIdeal (j ≫ i) := by
  let a := Scheme.Modules.unitToPushforwardUnit i
  let b := (Scheme.Modules.pushforward i).map (Scheme.Modules.unitToPushforwardUnit j)
  let e := (Scheme.Modules.pushforwardComp j i).app Y.unitModule
  have he : (a ≫ b) ≫ e.hom = Scheme.Modules.unitToPushforwardUnit (j ≫ i) := by
    rw [Category.assoc]
    exact Scheme.Modules.unitToPushforwardUnit_comp j i
  exact (kernelCompMono (a ≫ b) e.hom).symm ≪≫ kernelIsoOfEq he

def immersionIdealSequence_rightIso {Y S X : Scheme.{u}} (j : Y ⟶ S) (i : S ⟶ X) :
    (immersionIdealSequence j i).X₃ ≅ (Scheme.Modules.pushforward i).obj (immersionIdeal j) := by
  let F := Scheme.Modules.pushforward i
  let : F.IsRightAdjoint := (Scheme.Modules.pullbackPushforwardAdjunction i).isRightAdjoint
  exact (PreservesKernel.iso F (Scheme.Modules.unitToPushforwardUnit j)).symm

end HartshorneC

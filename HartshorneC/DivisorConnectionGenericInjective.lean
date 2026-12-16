module

public import HartshorneC.DivisorConnectionGenericPoint
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.BaseChangeSections
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Injectivity of the rational reading for a smooth integral scheme

On each nonempty affine open, the map to the generic point comes from a
localization of a smooth algebra. Its Kähler module is projective, so
localization is injective. The sheaf property and the affine basis extend
injectivity to every nonempty open.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Hom Stacks.AlgebraicGeometry.AffineDifferentials
open Stacks.AlgebraicGeometry.AffineDifferentialsIso
open scoped KaehlerDifferential

namespace HartshorneC.DivisorConnection

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y] (f : Y ⟶ Spec (.of k))

local notation "K" => Y.functionField
local notation "η" => Y.fromSpecStalk (genericPoint Y)
local notation "pη" => Spec.map (genericSpecRingHom f)
local notation "Ω" => relativeDifferentials f
local notation "Ωη" => relativeDifferentials pη

/-- On an affine open of a smooth integral scheme the generic differential
reading is injective by localization of a torsion-free Kähler module. -/
theorem genericPullbackForm_injective_affine [Smooth f] (U : Y.Opens) (hU : IsAffineOpen U)
    (hne : Nonempty U) : Function.Injective (genericPullbackForm f U hne) := by
  let R := Γ(Spec (.of k), ⊤)
  let A := Γ(Y, U)
  let B := Γ(Spec K, ⊤)
  let hAU : U ≤ f ⁻¹ᵁ ⊤ := le_top
  let hBη : (⊤ : (Spec K).Opens) ≤ η ⁻¹ᵁ U := genericSpec_le_preimage U hne
  let hB : (⊤ : (Spec K).Opens) ≤ pη ⁻¹ᵁ ⊤ := le_top
  have hy : genericPoint Y ∈ U :=
    ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr (by simpa using hne)
  let S := (hU.primeIdealOf ⟨genericPoint Y, hy⟩).asIdeal.primeCompl
  let : Algebra R A := (f.appLE ⊤ U hAU).hom.toAlgebra
  let : Algebra A B := ((η).appLE U ⊤ hBη).hom.toAlgebra
  let : Algebra R B := ((pη).appLE ⊤ ⊤ hB).hom.toAlgebra
  let : IsScalarTower R A B := isScalarTower_appLE η f pη (genericSpec_comm f) ⊤ U ⊤ hAU hBη hB
  let : IsLocalization S B := isLocalization_sections_fromSpecStalk (genericPoint Y) hU hy
  let := hne
  let : IsDomain A := Function.Injective.isDomain (Y.germToFunctionField U).hom
    (Y.germToFunctionField_injective U)
  let : Algebra.Smooth R A := (f.smooth_appLE (isAffineOpen_top _) hU hAU).toAlgebra
  let : Module.Projective A Ω[A⁄R] := Algebra.FormallySmooth.projective_kaehlerDifferential
  let : Module.Flat A Ω[A⁄R] := inferInstance
  let : Module.IsTorsionFree A Ω[A⁄R] := Module.Flat.isTorsionFree
  let L : Ω[A⁄R] →ₗ[A] (Ω).val.obj (op U) := (kaehlerToSections f ⊤ U hAU).hom
  let L' : Ω[B⁄R] →ₗ[B] (Ωη).val.obj (op ⊤) := (kaehlerToSections pη ⊤ ⊤ hB).hom
  let mapΩ := KaehlerDifferential.map R R A B
  have hmap : Function.Injective mapΩ := by
    have := KaehlerDifferential.isLocalizedModule_map R A B S
    apply (IsLocalizedModule.injective_iff_isRegular S mapΩ).mpr
    intro t
    have ht : (t : A) ≠ 0 := by
      intro hz
      apply t.property
      rw [hz]
      exact Ideal.zero_mem _
    exact IsSMulRegular.of_ne_zero (M := Ω[A⁄R]) ht
  have hL : Function.Bijective L := by
    let : IsIso (kaehlerToSections f ⊤ U hAU) :=
      isIso_kaehlerToSections f hU hAU (isAffineOpen_top _)
    exact ConcreteCategory.bijective_of_isIso (kaehlerToSections f ⊤ U hAU)
  have hL' : Function.Bijective L' := by
    let : IsIso (kaehlerToSections pη ⊤ ⊤ hB) :=
      isIso_kaehlerToSections pη (isAffineOpen_top _) hB (isAffineOpen_top _)
    exact ConcreteCategory.bijective_of_isIso (kaehlerToSections pη ⊤ ⊤ hB)
  have hcompat (x : Ω[A⁄R]) : genericPullbackForm f U hne (L x) = L' (mapΩ x) := by
    have hx : x ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
      rw [KaehlerDifferential.span_range_derivation]
      exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨a, rfl⟩ := hy
        change genericPullbackForm f U hne
            ((kaehlerToSections f ⊤ U hAU).hom (CommRingCat.KaehlerDifferential.d a)) = _
        rw [kaehlerToSections_d, genericPullbackForm_d]
        dsimp only [mapΩ]
        rw [KaehlerDifferential.map_D]
        exact (kaehlerToSections_d pη ⊤ ⊤ hB (((η).appLE U ⊤ hBη).hom a)).symm
    | zero => simp only [map_zero]
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | smul a x _ hx =>
        rw [L.map_smul, genericPullbackForm_smul, hx, mapΩ.map_smul]
        exact (L'.map_smul (algebraMap A B a) (mapΩ x)).symm
  intro a b hab
  obtain ⟨x, rfl⟩ := hL.surjective a
  obtain ⟨y, rfl⟩ := hL.surjective b
  apply congrArg L
  apply hmap
  apply hL'.injective
  rw [← hcompat, ← hcompat, hab]

/-- A relative differential on a nonempty open of a smooth integral scheme
is determined by its image in the function field. -/
theorem genericForm_injective [Smooth f] (U : Y.Opens) (hne : Nonempty U) :
    Function.Injective (genericForm f U hne) := by
  intro a b hab
  apply TopCat.Presheaf.section_ext ⟨(Ω).presheaf, (Ω).isSheaf⟩ U a b
  intro x hx
  obtain ⟨V, hV, hmem, hle⟩ := (Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens) hx
  have hneV : Nonempty V := ⟨⟨x, hmem⟩⟩
  have hres : restrictSection Ω hle a = restrictSection Ω hle b := by
    apply genericPullbackForm_injective_affine f V hV hneV
    apply (genericKaehlerEquiv f).symm.injective
    change genericForm f V hneV (restrictSection Ω hle a) = genericForm f V hneV (restrictSection Ω hle b)
    rw [genericForm_restrict f hle hne hneV a, genericForm_restrict f hle hne hneV b, hab]
  rw [← (Ω).presheaf.germ_res_apply (homOfLE hle) x hmem a,
    ← (Ω).presheaf.germ_res_apply (homOfLE hle) x hmem b]
  exact congrArg ((Ω).presheaf.germ V x hmem) hres

/-- The rational reading required by the connection criterion, for a smooth
integral scheme over a field. -/
def smoothGenericDifferentialReading [Smooth f] :
    letI := genericSpecAlgebra f
    RationalDifferentialReading f (KaehlerDifferential.D k K) :=
  genericDifferentialReading f (genericForm_injective f)

#print axioms genericPullbackForm_injective_affine
#print axioms genericForm_injective
#print axioms smoothGenericDifferentialReading

end HartshorneC.DivisorConnection

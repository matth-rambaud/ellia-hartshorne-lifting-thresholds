module

public import HartshorneC.IncidenceLegendreDifferentialAlgebra
public import HartshorneC.IncidenceLegendreDifferentialPullback
public import HartshorneC.IncidenceLegendreDifferentialSpecialization
public import StacksFrontier.AlgebraicGeometry.Flatness.SheafFlatAffineSections
public import StacksFrontier.AlgebraicGeometry.FiberRank.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.DifferentialsLocallyFree

/-! Reduction and division by p for relative differentials on the affine opens of the Witt lift. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Hom
open scoped TensorProduct ChangeOfRings

namespace HartshorneC.IncidenceLegendre

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

local notation "Ω" => Scheme.Hom.relativeDifferentials

private theorem pullDifferential_affine_exact
    {Y Y' S S' : Scheme.{u}} (j : Y' ⟶ Y) (q : Y ⟶ S) (q' : Y' ⟶ S') (b : S' ⟶ S)
    (hj : j ≫ q = q' ≫ b) [IsIso (relativeDifferentialsMap j q q' b hj)]
    (U : Y.Opens) (V : Y'.Opens) (hV : V ≤ j ⁻¹ᵁ U)
    (hUaff : IsAffineOpen U) (hVaff : IsAffineOpen V)
    (hs : Function.Surjective (j.appLE U V hV).hom) (r : Γ(Y, U))
    (hk : RingHom.ker (j.appLE U V hV).hom = Ideal.span {r}) :
    Function.Surjective (pullDifferential j q q' b hj U V hV) ∧
      ∀ ω : Γ(Ω q, U), pullDifferential j q q' b hj U V hV ω = 0 ↔
        ∃ η : Γ(Ω q, U), r • η = ω := by
  let c := relativeDifferentialsMap j q q' b hj
  let : (Ω q).IsQuasicoherent := isQuasicoherent_relativeDifferentials q
  have hc : Function.Bijective (c.app V) := ConcreteCategory.bijective_of_isIso (c.app V)
  refine ⟨?_, fun ω => ?_⟩
  · intro y
    obtain ⟨z, hz⟩ := hc.surjective y
    obtain ⟨w, hw⟩ :=
      Stacks.Conormal.pullbackSection_surjective j (Ω q) hV hUaff hVaff hs z
    refine ⟨w, ?_⟩
    rw [pullDifferential_apply, hw]
    exact hz
  · rw [pullDifferential_apply]
    change c.app V (Scheme.Modules.pullbackSection j (Ω q) U V hV ω) = 0 ↔ _
    have hc0 : c.app V 0 = 0 := (c.app V).hom.map_zero
    rw [← hc0, hc.injective.eq_iff, Stacks.Conormal.pullbackSection_eq_zero_iff j
      (Ω q) hV hUaff hVaff hs, hk, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, eq_comm]

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k]

local notation "W₂" => TruncatedWittVector p 2 k
local notation "red" => OddLegendre.wittReduction p k

variable (param : TruncatedWittVector p 2 k)

local notation "X" => AlgebraicGeometry.ModuliEllipticCurves.PointedFamily.total (family param)
local notation "X₀" => AlgebraicGeometry.ModuliEllipticCurves.PointedFamily.total (family (red param))
local notation "f" => AlgebraicGeometry.ModuliEllipticCurves.PointedFamily.map (family param)
local notation "f₀" => AlgebraicGeometry.ModuliEllipticCurves.PointedFamily.map (family (red param))
local notation "i" => mapFamily red param
local notation "g" => wittReductionSpec p k
local notation "cartesian" => isPullback_specialization p k param

/-- Relative differential reduction along the actual Witt special fibre. -/
abbrev reduceDifferential (U : (X).Opens) : Γ(Ω f, U) →+ Γ(Ω f₀, i ⁻¹ᵁ U) :=
  pullDifferential i f f₀ g (cartesian).w U (i ⁻¹ᵁ U) le_rfl

/-- Relative differential reduction on global sections. -/
abbrev reduceGlobalDifferential : Γ(Ω f, ⊤) →+ Γ(Ω f₀, ⊤) :=
  pullGlobalDifferential i f f₀ g (cartesian).w

theorem isClosedImmersion_specialization : IsClosedImmersion i :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (cartesian).flip
    (isClosedImmersion_wittReductionSpec p k)

theorem reduceDifferential_restrict {U V : (X).Opens} (h : V ≤ U) (ω : Γ(Ω f, U)) :
    (Ω f₀).presheaf.map (homOfLE ((i).preimage_mono h)).op (reduceDifferential p k param U ω) =
      reduceDifferential p k param V ((Ω f).presheaf.map (homOfLE h).op ω) :=
  pullDifferential_restrict i f f₀ g (cartesian).w h ω

theorem reduceDifferential_smul (U : (X).Opens) (a : Γ(X, U)) (ω : Γ(Ω f, U)) :
    reduceDifferential p k param U (a • ω) = (i).app U a • reduceDifferential p k param U ω :=
  pullDifferential_smul i f f₀ g (cartesian).w U a ω

theorem reduceDifferential_d (U : (X).Opens) (a : Γ(X, U)) :
    reduceDifferential p k param U ((universalRelativeDerivation f).d a) =
      (universalRelativeDerivation f₀).d ((i).app U a) :=
  pullDifferential_preimage_d i f f₀ g (cartesian).w U a

theorem reduceDifferential_top_zero_of_global_zero (ω : Γ(Ω f, ⊤))
    (hω : reduceGlobalDifferential p k param ω = 0) :
    reduceDifferential p k param ⊤ ω = 0 :=
  pullDifferential_top_zero_of_global_zero i f f₀ g (cartesian).w ω hω

variable [CharP k p]

/-- On an affine open the special-fibre differential map is a quotient map
with kernel the image of multiplication by p. -/
theorem affine_reduceDifferential_exact [PerfectRing k p] (U : (X).Opens) (hU : IsAffineOpen U) :
    Function.Surjective (reduceDifferential p k param U) ∧
      ∀ ω : Γ(Ω f, U), reduceDifferential p k param U ω = 0 ↔
        ∃ η : Γ(Ω f, U), p • η = ω := by
  let : IsClosedImmersion i := isClosedImmersion_specialization p k param
  let V := i ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage i
  have hsurj := Scheme.Hom.app_surjective i U hU
  have hsurj' : Function.Surjective ((i).appLE U V le_rfl).hom := by
    rwa [Scheme.Hom.appLE_preimage_self]
  have hk : RingHom.ker ((i).appLE U V le_rfl).hom = Ideal.span {(p : Γ(X, U))} := by
    rw [Scheme.Hom.appLE_preimage_self]
    exact ker_specialization_app p k param U hU
  let : IsIso (relativeDifferentialsMap i f f₀ g (cartesian).w) :=
    isIso_relativeDifferentialsMap_of_isPullback i f₀ f g cartesian
  simpa only [Nat.cast_smul_eq_nsmul] using
    pullDifferential_affine_exact i f f₀ g (cartesian).w U V le_rfl hU hV hsurj' (p : Γ(X, U)) hk

theorem exists_nsmul_affine_differential_of_nsmul_eq_zero [PerfectRing k p] [Smooth f]
    (U : (X).Opens) (hU : IsAffineOpen U) {ω : Γ(Ω f, U)} (hω : p • ω = 0) :
    ∃ η : Γ(Ω f, U), p • η = ω := by
  let A := Γ(X, U)
  let M := Γ(Ω f, U)
  let : Algebra W₂ A := (baseSections f U).hom.toAlgebra
  let : Module W₂ M := Module.compHom M (algebraMap W₂ A)
  let : IsScalarTower W₂ A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : Module.Flat W₂ A := RingHom.flat_algebraMap_iff.mp
    (RingHom.Flat.comp (.of_bijective (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of W₂)).inv))
      ((f).flat_appLE (isAffineOpen_top (Spec (CommRingCat.of W₂))) hU (by simp)))
  let : (Ω f).IsQuasicoherent := isQuasicoherent_relativeDifferentials f
  let : SheafOfModules.IsFiniteLocallyFree (R := (X).ringCatSheaf) (Ω f) :=
    isFiniteLocallyFree_relativeDifferentials f
  let : Module.Flat A M :=
    flat_sections_of_isFlat (Ω f) (Scheme.Modules.isFlat_of_isFiniteLocallyFree (Ω f)) hU
  let : Module.Flat W₂ M := Module.Flat.trans W₂ A M
  exact exists_nsmul_of_nsmul_eq_zero_flat M (OddLegendre.exactPrimeReduction_witt p k) hω

#print axioms affine_reduceDifferential_exact
#print axioms exists_nsmul_affine_differential_of_nsmul_eq_zero

end HartshorneC.IncidenceLegendre

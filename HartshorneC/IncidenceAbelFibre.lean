module

public import HartshorneC.IncidenceAbelRestriction
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeUnits
public import StacksFrontier.AlgebraicGeometry.Scheme.ResidueFieldMapFromSpec

/-! Transfer of integral fibres and divisor regularity across comparison squares. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Divisors (IsEffectiveCartierDivisor)

namespace HartshorneC.IncidenceAbel

universe u

set_option backward.isDefEq.respectTransparency false

variable {S S₀ Y Y₀ : Scheme.{u}} {f : Y ⟶ S} {f₀ : Y₀ ⟶ S₀} {b : S₀ ⟶ S}
  {r : Y₀ ⟶ Y} (hsq : IsPullback r f₀ f b)

/-- The comparison of scheme-theoretic fibres at corresponding points of a Cartesian square. -/
abbrev fibreComparison (x₀ : S₀) : f₀.fiber x₀ ⟶ f.fiber (b x₀) :=
  pullback.map _ _ _ _ r (Spec.map (b.residueFieldMap x₀)) b hsq.w.symm (by simp)

@[reassoc (attr := simp)]
theorem fibreComparison_fiberι (x₀ : S₀) :
    fibreComparison hsq x₀ ≫ f.fiberι (b x₀) = f₀.fiberι x₀ ≫ r :=
  pullback.map_fst _ _ _ _ _ _ _ _ _

instance (x₀ : S₀) [IsIso (b.residueFieldMap x₀)] : IsIso (fibreComparison hsq x₀) :=
  (isPullback_fiberToSpecResidueField_of_isPullback hsq x₀).isIso_fst_of_isIso

include hsq in
/-- The source fibre of a Cartesian square with an isomorphic residue field is integral if the
original fibre is integral. -/
theorem isIntegral_fibre_of_isIso_residueFieldMap (x₀ : S₀) [IsIso (b.residueFieldMap x₀)]
    [IsIntegral (f.fiber (b x₀))] : IsIntegral (f₀.fiber x₀) := by
  let e := asIso (fibreComparison hsq x₀)
  have : Nonempty (f₀.fiber x₀) := ⟨e.inv (Classical.choice inferInstance)⟩
  exact isIntegral_of_isOpenImmersion e.hom

include hsq in
/-- For a closed immersion surjective on points, integrality of fibres ascends from the
closed base change. -/
theorem isIntegral_fibre_of_surjective_closedImmersion [IsClosedImmersion b]
    (hb : Function.Surjective b) (hIntegral : ∀ x₀, IsIntegral (f₀.fiber x₀))
    (x : S) : IsIntegral (f.fiber x) := by
  obtain ⟨x₀, rfl⟩ := hb x
  have : IsIso (b.residueFieldMap x₀) :=
    isIso_residueFieldMap_of_stalkMap_surjective b x₀ (b.stalkMap_surjective x₀)
  have : IsIntegral (f₀.fiber x₀) := hIntegral x₀
  let e := asIso (fibreComparison hsq x₀)
  have : Nonempty (f.fiber (b x₀)) := ⟨e.hom (Classical.choice inferInstance)⟩
  exact isIntegral_of_isOpenImmersion e.inv

include hsq in
/-- Fibrewise effectivity as Cartier divisors is preserved by restricting the base along an
open immersion. -/
theorem isEffectiveCartierDivisor_comap_fibre_of_isOpenImmersion [IsOpenImmersion b]
    (D : Y.IdealSheafData) (hD : ∀ x, IsEffectiveCartierDivisor (D.comap (f.fiberι x)))
    (x₀ : S₀) : IsEffectiveCartierDivisor ((D.comap r).comap (f₀.fiberι x₀)) := by
  rw [← Scheme.IdealSheafData.comap_comp, ← fibreComparison_fiberι hsq x₀,
    Scheme.IdealSheafData.comap_comp]
  exact Stacks.Divisors.isPullbackDefined_of_flat (fibreComparison hsq x₀) _ (hD (b x₀))

include hsq in
/-- A section whose reduced zero scheme is Cartier on each reduced fibre cannot vanish
identically on any fibre over the original base. -/
theorem section_fibre_ne_zero_of_reduction_comap (hb : Function.Surjective b)
    (L : Y.Modules) [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L]
    (s : Γ(L, ⊤)) (D₀ : Y₀.IdealSheafData)
    (hs : (Stacks.Divisors.zeroScheme Y L s).comap r = D₀)
    (hNonempty : ∀ x₀, Nonempty (f₀.fiber x₀))
    (hD₀ : ∀ x₀, IsEffectiveCartierDivisor (D₀.comap (f₀.fiberι x₀)))
    (x : S) : pullbackGlobalSections (f.fiberι x) L s ≠ 0 := by
  obtain ⟨x₀, rfl⟩ := hb x
  let L₀ := (Scheme.Modules.pullback r).obj L
  let s₀ : Γ(L₀, ⊤) := pullbackGlobalSections r L s
  have : SheafOfModules.IsInvertible Y₀.sheaf.obj Y₀.ringCatSheaf.property L₀ :=
    Stacks.Divisors.pullback_isInvertible r L
  let j := f₀.fiberι x₀
  let Lx := (Scheme.Modules.pullback j).obj L₀
  have : SheafOfModules.IsInvertible (f₀.fiber x₀).sheaf.obj
      (f₀.fiber x₀).ringCatSheaf.property Lx := Stacks.Divisors.pullback_isInvertible j L₀
  have : Nonempty (f₀.fiber x₀) := hNonempty x₀
  refine Stacks.AbelMap.pullbackGlobalSections_ne_zero_of_comp r j (f.fiberι (b x₀))
    (fibreComparison hsq x₀) (fibreComparison_fiberι hsq x₀) L s ?_
  have hCartier : IsEffectiveCartierDivisor
      (Stacks.Divisors.zeroScheme _ Lx (pullbackGlobalSections j L₀ s₀)) := by
    change IsEffectiveCartierDivisor (Stacks.Divisors.zeroScheme _ _ (pullbackGlobalSections j L₀ s₀))
    rw [Stacks.Divisors.zeroScheme_pullback]
    have hs₀ : Stacks.Divisors.zeroScheme Y₀ L₀ s₀ = D₀ :=
      (Stacks.Divisors.zeroScheme_pullback r L s).trans hs
    rw [hs₀]
    exact hD₀ x₀
  exact Stacks.Divisors.ne_zero_of_isEffectiveCartierDivisor_zeroScheme Lx _ hCartier

#print axioms isIntegral_fibre_of_surjective_closedImmersion
#print axioms section_fibre_ne_zero_of_reduction_comap

end HartshorneC.IncidenceAbel

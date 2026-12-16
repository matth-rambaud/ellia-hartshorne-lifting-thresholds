module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.DimensionFormula
public import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension

/-!
The first three proofs are adapted from the pinned AxiomMath/Stacks
modules Morphisms.Smooth.DimensionFormula and
Chow.RelativeCycles.SmoothSupportSpecialization (Apache 2.0).
This keeps the argument independent of the theory of Chow groups.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry

namespace HartshorneC

universe u

theorem smooth_over_field_CM {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [Smooth p] : IsCohenMacaulay X := by
  rw [isCohenMacaulay_iff]
  intro x
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let A := Γ(Spec (.of k), ⊤)
  let B := Γ(X, U)
  let e : A ≃+* k := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  let : IsRegularRing A := IsRegularRing.of_ringEquiv e.symm
  let : Algebra A B := (p.appLE ⊤ U le_top).hom.toAlgebra
  let : Algebra.Smooth A B := p.smooth_appLE (isAffineOpen_top _) hU le_top
  let : IsRegularRing B := Algebra.isRegularRing_of_smooth A B
  refine ⟨⟨U, hU⟩, hx, inferInstance, ?_⟩
  rw [isCohenMacaulayRing_iff]
  intro q _
  let R := Localization.AtPrime q
  have hne : IsLocalRing.maximalIdeal R • (⊤ : Submodule R R) ≠ ⊤ := by
    simpa using (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hd : localRingDepth R = Module.depth R (IsLocalRing.maximalIdeal R) R := by
    rw [localRingDepth, Module.depth, ite_eq_right hne]
    exact le_antisymm (iSup_le fun s => le_iSup₂_of_le s.val s.property le_rfl)
      (iSup_le fun rs => iSup_le fun hrs => le_iSup_of_le ⟨rs, hrs⟩ le_rfl)
  change (localRingDepth R : WithBot ℕ∞) = ringKrullDim R
  rw [hd]
  exact_mod_cast
    (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay R).2

theorem smooth_local_dimension
    {k : Type u} [Field k] {Y : Scheme.{u}} (n : ℕ) (p : Y ⟶ Spec (.of k))
    [SmoothOfRelativeDimension n p] (y : Y) :
    topologicalKrullDimAt Y y = (n : WithBot ℕ∞) := by
  have hfiber := fiberDimensionAt_eq_of_smoothOfRelativeDimension p n y
  have hpre : p ⁻¹' {p y} = Set.univ := by
    ext z
    change p z = p y ↔ True
    exact ⟨fun _ ↦ trivial, fun _ ↦ Subsingleton.elim _ _⟩
  let e : p.fiber (p y) ≃ₜ Y :=
    (p.fiberHomeo (p y)).trans ((Homeomorph.setCongr hpre).trans (Homeomorph.Set.univ Y))
  have he : e (p.asFiber y) = y := by
    simp [e, Scheme.Hom.asFiber]
    rfl
  have hdim : topologicalKrullDimAt (p.fiber (p y)) (p.asFiber y) =
      topologicalKrullDimAt Y y := by
    simpa only [he] using topologicalKrullDimAt_eq_of_homeomorph e (p.asFiber y)
  rw [← hdim, hfiber]

/-- A nonempty scheme smooth of relative dimension `n` over a field has topological Krull
dimension `n`: its dimension at every point is `n`. -/
theorem smooth_dimension
    {k : Type u} [Field k] {Y : Scheme.{u}} [Nonempty Y] (n : ℕ) (p : Y ⟶ Spec (.of k))
    [SmoothOfRelativeDimension n p] : topologicalKrullDim Y = (n : WithBot ℕ∞) := by
  have hloc (y : Y) : localKrullDim Y y = (n : WithBot ℕ∞) := by
    rw [← topologicalKrullDimAt_eq_localKrullDim]
    exact smooth_local_dimension n p y
  rw [topologicalKrullDim_eq_iSup_localKrullDim, iSup_congr hloc, iSup_const]


theorem smooth_equidimensional {k : Type u} [Field k] {Y : Scheme.{u}}
    (n : ℕ) (p : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension n p] :
    Equidimensional Y := by
  have := SmoothOfRelativeDimension.smooth n p
  exact equidimensional_of_topologicalKrullDimAt_eq k Y p (smooth_local_dimension n p)

end HartshorneC

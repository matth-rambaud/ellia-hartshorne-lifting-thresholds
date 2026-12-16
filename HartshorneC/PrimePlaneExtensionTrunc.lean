module

public import HartshorneC.PrimePlaneExtensionDVR
public import HartshorneC.FiniteOrder
public import HartshorneC.Specialization

/-! Equally ramified residue extension and base change of truncated embedded lifts. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HartshorneC.PrimePlane

/-- A coefficient map induces a map between truncations at the same order. -/
def truncCoefficientMap {R B : Type} [CommRing R] [CommRing B]
    (j : R →+* B) (π : R) (n : ℕ) : Trunc π n →+* Trunc (j π) n := by
  refine Ideal.quotientMap _ j ?_
  rw [Ideal.span_singleton_le_iff_mem]
  change j (π ^ n) ∈ Ideal.span ({j π ^ n} : Set B)
  rw [map_pow]
  exact Ideal.subset_span (by simp)

theorem truncCoefficientMap_truncMap {R B : Type} [CommRing R] [CommRing B]
    (j : R →+* B) (π : R) (n : ℕ) (r : R) :
    truncCoefficientMap j π n (truncMap π n r) = truncMap (j π) n (j r) :=
  Ideal.quotientMap_mk

namespace DvrResidueExtension

variable {R K L : Type} [CommRing R] [Field K] [Field L]
variable {red : R →+* K} {π : R} {η : K →+* L}
variable (D : DvrResidueExtension red π η)

theorem reduction_uniformizer_eq_zero (hπ : red π = 0) : D.reduction (D.algebraHom π) = 0 := by
  change (D.reduction.comp D.algebraHom) π = 0
  rw [D.commutes, RingHom.comp_apply, hπ, map_zero]

/-- The valuation of the prime element (p) is unchanged because the
image of the old uniformizer still generates the maximal ideal. -/
theorem ramification_associated {p e : ℕ} (h : Associated (p : R) (π ^ e)) :
    Associated (p : D.ring) (D.algebraHom π ^ e) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨Units.map D.algebraHom.toMonoidHom u, ?_⟩
  change (p : D.ring) * D.algebraHom (u : R) = D.algebraHom π ^ e
  simpa only [map_mul, map_natCast, map_pow] using congrArg D.algebraHom hu

/-- The truncated coefficient map commutes with the two special-fibre maps. -/
theorem trunc_reduction_commutes (hπ : red π = 0) {n : ℕ} (hn : 0 < n) :
    (truncRed D.reduction (D.reduction_uniformizer_eq_zero hπ) hn).comp
        (truncCoefficientMap D.algebraHom π n) =
      η.comp (truncRed red hπ hn) := by
  apply RingHom.ext
  intro x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  change truncRed D.reduction (D.reduction_uniformizer_eq_zero hπ) hn
    (truncCoefficientMap D.algebraHom π n (truncMap π n r)) =
    η (truncRed red hπ hn (truncMap π n r))
  rw [truncCoefficientMap_truncMap, truncRed_map, truncRed_map]
  exact DFunLike.congr_fun D.commutes r

/-- A flat embedded lift remains a flat embedded lift after the equally
ramified extension at exactly the same truncation order. -/
theorem changeBase_trunc {k : Type} [Field k] {C : Scheme} {i : C ⟶ P3 (.of k)}
    (f : k →+* K) (hπ : red π = 0) {n : ℕ} (hn : 0 < n)
    (h : HasFlatEmbeddedLift (extended i (CommRingCat.ofHom f))
      (CommRingCat.ofHom (truncRed red hπ hn))) :
    HasFlatEmbeddedLift (extended i (CommRingCat.ofHom (η.comp f)))
      (CommRingCat.ofHom (truncRed D.reduction (D.reduction_uniformizer_eq_zero hπ) hn)) := by
  rw [CommRingCat.ofHom_comp]
  apply h.changeBase (CommRingCat.ofHom η) (CommRingCat.ofHom (truncCoefficientMap D.algebraHom π n))
  rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, D.trunc_reduction_commutes hπ hn]

end DvrResidueExtension

/-- The length-`2e+1` obstruction restricted to residue fields containing
the cubic field. -/
def NoTwiceOrderLiftOverCubic (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    {C : Scheme} (i : C ⟶ P3 (.of k)) : Prop :=
  ∀ (K : Type) [Field K] (f : k →+* K) (_ : CubicField p →+* K)
    (R : Type) [CommRing R] [IsDomain R] [CharZero R] [IsDiscreteValuationRing R]
    (red : R →+* K), Function.Surjective red →
    ∀ (π : R) (e : ℕ), Irreducible π → 0 < e → ∀ (hπ : red π = 0),
      Associated (p : R) (π ^ e) →
      ¬ HasFlatEmbeddedLift (extended i (CommRingCat.ofHom f))
        (CommRingCat.ofHom (truncRed red hπ (Nat.succ_pos (2 * e))))

/-- Excluding lifts after the residue field contains the cubic field
already excludes lifts over every residue field. -/
theorem NoTwiceOrderLiftOverCubic.implies_noTwiceOrderLift
    {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    {C : Scheme} {i : C ⟶ P3 (.of k)} (h : NoTwiceOrderLiftOverCubic p i) :
    NoTwiceOrderLift p i := by
  intro K _ f R _ _ _ _ red hred π e hi he hπ hpe hlift
  have : CharP K p := charP_of_injective_ringHom f.injective p
  obtain ⟨L, _, η, ι, ⟨D⟩⟩ := exists_equally_ramified_cubic_extension red hred hi
  exact h L (η.comp f) ι D.ring D.reduction D.reduction_surjective
    (D.algebraHom π) e D.uniformizer he (D.reduction_uniformizer_eq_zero hπ)
    (D.ramification_associated hpe) (D.changeBase_trunc f hπ (Nat.succ_pos (2 * e)) hlift)

#print axioms DvrResidueExtension.ramification_associated
#print axioms DvrResidueExtension.trunc_reduction_commutes
#print axioms DvrResidueExtension.changeBase_trunc
#print axioms NoTwiceOrderLiftOverCubic.implies_noTwiceOrderLift

end HartshorneC.PrimePlane

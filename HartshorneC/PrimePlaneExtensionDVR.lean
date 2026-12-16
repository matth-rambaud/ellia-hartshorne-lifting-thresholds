module

public import HartshorneC.PrimePlaneArrangement
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-! A finite separable residue extension can be realized without changing a uniformizer. -/

@[expose] public section

open IsLocalRing Polynomial

namespace HartshorneC.PrimePlane

/-- A mixed-characteristic DVR extension over a specified residue-field map,
in which the original uniformizer is still a uniformizer. -/
structure DvrResidueExtension {R K L : Type} [CommRing R] [Field K] [Field L]
    (red : R →+* K) (π : R) (η : K →+* L) where
  ring : Type
  [commRing : CommRing ring]
  [isDomain : IsDomain ring]
  [charZero : CharZero ring]
  [isDvr : IsDiscreteValuationRing ring]
  algebraHom : R →+* ring
  reduction : ring →+* L
  reduction_surjective : Function.Surjective reduction
  commutes : reduction.comp algebraHom = η.comp red
  uniformizer : Irreducible (algebraHom π)

attribute [instance] DvrResidueExtension.commRing DvrResidueExtension.isDomain
  DvrResidueExtension.charZero DvrResidueExtension.isDvr

/-- Realize a finite separable residue extension by adjoining a root of a
monic lift of the minimum polynomial of a primitive element. -/
theorem exists_dvrResidueExtension {R K L : Type} [CommRing R] [IsDomain R]
    [CharZero R] [IsDiscreteValuationRing R] [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (red : R →+* K) (hred : Function.Surjective red) {π : R} (hπ : Irreducible π) :
    Nonempty (DvrResidueExtension red π (algebraMap K L)) := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element K L
  let q := minpoly K a
  have hint : IsIntegral K a := IsIntegral.of_finite K a
  have hq : q.Monic := minpoly.monic hint
  have hqirr : Irreducible q := minpoly.irreducible hint
  have hqdeg : 0 < q.natDegree := minpoly.natDegree_pos hint
  obtain ⟨P, hPmap, hdeg, hP⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective hred q) hq
  have hker := IsLocalRing.ker_eq_maximalIdeal red hred
  let ev : ResidueField R →+* K := Ideal.Quotient.lift (maximalIdeal R) red (by
    intro r hr
    exact RingHom.mem_ker.mp (hker.symm ▸ hr))
  have hev : ev.comp (residue R) = red := rfl
  have hirr : Irreducible (P.map (residue R)) := by
    apply Polynomial.Monic.irreducible_of_irreducible_map ev _ (hP.map (residue R))
    rwa [Polynomial.map_map, hev, hPmap]
  let B := AdjoinRoot P
  have hdom : IsDomain B := AdjoinRoot.isDomain_of_prime
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (Polynomial.Monic.irreducible_of_irreducible_map (residue R) _ hP hirr))
  let M := (maximalIdeal R).map (AdjoinRoot.of P)
  have hmax : M.IsMaximal := by
    have hfield : IsField (AdjoinRoot (P.map (residue R))) :=
      (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp
        (PrincipalIdealRing.isMaximal_of_irreducible hirr)
    exact Ideal.Quotient.maximal_of_isField _ (MulEquiv.isField hfield
      (AdjoinRoot.quotEquivQuotMap P (maximalIdeal R)).toRingEquiv.toMulEquiv)
  have hfinite : Module.Finite R B := hP.finite_adjoinRoot
  have hintegral : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  have hlocal : IsLocalRing B := IsLocalRing.of_unique_max_ideal ⟨M, hmax, by
    intro J hJ
    have hcomap : J.comap (AdjoinRoot.of P) = maximalIdeal R := by
      rw [← AdjoinRoot.algebraMap_eq]
      exact (IsLocalRing.isMaximal_iff R).mp
        (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) J)
    have hle : M ≤ J := Ideal.map_le_iff_le_comap.mpr hcomap.ge
    exact (hmax.eq_of_le hJ.ne_top hle).symm⟩
  have hspan : maximalIdeal B = Ideal.span {algebraMap R B π} := by
    rw [← (IsLocalRing.isMaximal_iff B).mp hmax]
    change (maximalIdeal R).map (AdjoinRoot.of P) = Ideal.span {algebraMap R B π}
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ, Ideal.map_span,
      Set.image_singleton, AdjoinRoot.algebraMap_eq]
  have hdegP : 0 < P.natDegree := by rwa [hdeg]
  have hj : Function.Injective (algebraMap R B) :=
    AdjoinRoot.of.injective_of_monic_of_degree_pos hP (natDegree_pos_iff_degree_pos.mp hdegP)
  have hchar : CharZero B := charZero_of_injective_ringHom hj
  have hnfield : ¬ IsField B := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hspan, Ideal.span_singleton_eq_bot]
    simpa using hj.ne hπ.ne_zero
  have hnoeth : IsNoetherianRing B := IsNoetherianRing.of_finite R B
  have hprincipal : (maximalIdeal B).IsPrincipal := by
    rw [hspan]
    infer_instance
  have hdvr : IsDiscreteValuationRing B :=
    ((IsDiscreteValuationRing.TFAE B hnfield).out 5 1).mp hprincipal
  let e : AdjoinRoot q ≃ₐ[K] L := (IntermediateField.adjoinRootEquivAdjoin K hint).trans
    ((IntermediateField.equivOfEq ha).trans IntermediateField.topEquiv)
  let g : B →+* AdjoinRoot q := AdjoinRoot.map red P q (hPmap ▸ dvd_rfl)
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨v, rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨w, rfl⟩ := Polynomial.map_surjective red hred v
    refine ⟨AdjoinRoot.mk P w, ?_⟩
    dsimp only [g]
    rw [AdjoinRoot.map, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map,
      ← AdjoinRoot.algebraMap_eq, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]
  refine ⟨{
    ring := B
    commRing := inferInstance
    isDomain := hdom
    charZero := hchar
    isDvr := hdvr
    algebraHom := algebraMap R B
    reduction := e.toRingHom.comp g
    reduction_surjective := e.surjective.comp hg
    commutes := ?_
    uniformizer := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hspan }⟩
  ext r
  change e (AdjoinRoot.map red P q (hPmap ▸ dvd_rfl) (AdjoinRoot.of P r)) =
    algebraMap K L (red r)
  rw [AdjoinRoot.map_of]
  exact e.commutes (red r)

/-- A characteristic-`p` field has a finite separable extension containing
the field with `p³` elements. -/
theorem exists_finite_separable_cubic_extension (p : ℕ) [Fact p.Prime] (K : Type)
    [Field K] [CharP K p] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (_ : Algebra.IsSeparable K L), Nonempty (CubicField p →+* L) := by
  let : Algebra (ZMod p) K := (ZMod.castHom (dvd_refl p) K).toAlgebra
  let P : (ZMod p)[X] := (Polynomial.X : (ZMod p)[X]) ^ (p ^ 3) - Polynomial.X
  let Q := P.map (algebraMap (ZMod p) K)
  let L := Q.SplittingField
  have hP : P.Separable := galois_poly_separable p (p ^ 3) (dvd_pow_self p (by decide))
  have hQ : Q.Separable := hP.map
  have hsep : Algebra.IsSeparable K L := Algebra.isSeparable_of_separable_splitting_field K L hQ
  have hs : (P.map (algebraMap (ZMod p) L)).Splits := by
    rw [IsScalarTower.algebraMap_eq (ZMod p) K L, ← Polynomial.map_map]
    exact SplittingField.splits Q
  have f : CubicField p →+* L := by
    change P.SplittingField →+* L
    exact (SplittingField.lift P hs).toRingHom
  exact ⟨L, inferInstance, inferInstance, inferInstance, hsep, ⟨f⟩⟩

/-- Extend the DVR until its residue field contains the cubic field, keeping
the chosen uniformizer. -/
theorem exists_equally_ramified_cubic_extension {p : ℕ} [Fact p.Prime]
    {R K : Type} [CommRing R] [IsDomain R] [CharZero R] [IsDiscreteValuationRing R]
    [Field K] [CharP K p] (red : R →+* K) (hred : Function.Surjective red)
    {π : R} (hπ : Irreducible π) :
    ∃ (L : Type) (_ : Field L) (η : K →+* L) (_ : CubicField p →+* L),
      Nonempty (DvrResidueExtension red π η) := by
  obtain ⟨L, _, _, _, _, ⟨f⟩⟩ := exists_finite_separable_cubic_extension p K
  exact ⟨L, inferInstance, algebraMap K L, f, exists_dvrResidueExtension red hred hπ⟩

#print axioms exists_dvrResidueExtension
#print axioms exists_finite_separable_cubic_extension
#print axioms exists_equally_ramified_cubic_extension

end HartshorneC.PrimePlane

module

public import StacksFrontier.AlgebraicGeometry.Variety.Geometric.GaloisInvariantClosed
public import StacksFrontier.AlgebraicGeometry.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
public import Mathlib.RingTheory.Etale.Field

@[expose] public noncomputable section

namespace HartshorneC

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable [FiniteDimensional k K] [IsGalois k K]

theorem primeFieldExtension_etale :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
  have : Algebra.FormallyEtale k K := Algebra.FormallyEtale.of_isSeparable k K
  have : Algebra.FinitePresentation k K := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have h : Algebra.Etale k K := ⟨inferInstance, inferInstance⟩
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).2 (RingHom.etale_algebraMap.mpr h)

omit [FiniteDimensional k K] [IsGalois k K] in
theorem primeFieldExtension_surjective :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
  constructor
  intro x
  exact ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩

/-- Descent of reduced ideal sheaves along a finite Galois field extension,
expressed with a chosen Cartesian model of the base change. -/
theorem exists_primeIdeal_of_galoisStable_support {X Y : Scheme}
    {f : X ⟶ Spec (.of k)} {fK : Y ⟶ Spec (.of K)} {q : Y ⟶ X}
    (h : IsPullback q fK f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (J : Y.IdealSheafData) (hJ : IsReduced J.subscheme)
    (hstable : ∀ σ : Gal(K/k), ∃ g : Y ⟶ Y, g ≫ q = q ∧
      g ≫ fK = fK ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) ∧
      g ⁻¹' (J.support : Set Y) = (J.support : Set Y)) :
    ∃ I : X.IdealSheafData, IsReduced I.subscheme ∧ I.comap q = J := by
  let e := h.isoPullback
  let Tbar := e.inv ⁻¹' (J.support : Set Y)
  have hClosed : IsClosed Tbar := J.support.isClosed.preimage e.inv.continuous
  have hGalois (σ : Gal(K/k)) : (galoisBaseChangeMap k K X f σ) ⁻¹' Tbar = Tbar := by
    obtain ⟨g, hgq, hgK, hgT⟩ := hstable σ
    have hcomp : g ≫ e.hom = e.hom ≫ galoisBaseChangeMap k K X f σ := by
      apply pullback.hom_ext
      · simp only [Category.assoc, galoisBaseChangeMap_fst, e,
          h.isoPullback_hom_fst, hgq]
      · simp only [Category.assoc, galoisBaseChangeMap_snd, e,
          h.isoPullback_hom_snd, hgK]
        rw [← Category.assoc, h.isoPullback_hom_snd]
    have hcomp' : galoisBaseChangeMap k K X f σ ≫ e.inv = e.inv ≫ g := by
      calc
        _ = e.inv ≫ (e.hom ≫ galoisBaseChangeMap k K X f σ) ≫ e.inv := by
          simp [← Category.assoc]
        _ = _ := by rw [← hcomp]; simp
    ext y
    change e.inv ((galoisBaseChangeMap k K X f σ) y) ∈ (J.support : Set Y) ↔
      e.inv y ∈ (J.support : Set Y)
    rw [← Scheme.Hom.comp_apply, hcomp', Scheme.Hom.comp_apply]
    exact Set.ext_iff.mp hgT (e.inv y)
  obtain ⟨T, hT, hEq⟩ := exists_closed_subset_with_preimage_eq_of_galois_invariant
    k K X f Tbar hClosed hGalois
  let C : Closeds X := ⟨T, hT⟩
  have hpre : (J.support : Set Y) = q ⁻¹' T := by
    ext y
    have he := Set.ext_iff.mp hEq (e.hom y)
    change (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
      (e.hom y) ∈ T ↔ e.inv (e.hom y) ∈ (J.support : Set Y) at he
    dsimp only [e] at he
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h.isoPullback_hom_fst,
      Iso.hom_inv_id] at he
    simpa using he.symm
  have : Etale q := MorphismProperty.of_isPullback (P := @Etale) h.flip primeFieldExtension_etale
  have hPull := Scheme.IdealSheafData.comap_vanishingIdeal_of_etale q C J.support hpre
  rw [← Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme J _ rfl] at hPull
  exact ⟨Scheme.IdealSheafData.vanishingIdeal C,
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal C, hPull⟩

/-- Effective Cartier-ness can be checked after a surjective étale pullback. -/
theorem primeCartier_of_etale_surjective {X Y : Scheme} (q : Y ⟶ X)
    [Etale q] [Surjective q] (I : X.IdealSheafData)
    (h : Stacks.Divisors.IsEffectiveCartierDivisor (I.comap q)) :
    Stacks.Divisors.IsEffectiveCartierDivisor I := by
  apply Stacks.Divisors.isEffectiveCartierDivisor_of_flat_universallyOpen_pointwise
  intro x
  exact ⟨Y, q, inferInstance, inferInstance, q.surjective x, h⟩

end HartshorneC

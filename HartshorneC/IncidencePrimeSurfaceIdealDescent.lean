module

public import HartshorneC.IncidencePrimeAmbientIdealDescent
public import StacksFrontier.AlgebraicGeometry.ClosedImmersion.IdealSheafComapMap

@[expose] public noncomputable section

namespace HartshorneC

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.ProjectiveCohomology Stacks.BaseAdicFiltration Stacks.Divisors

variable {k K α : Type} [Field k] [Field K] [Algebra k K] [Fintype α]
variable [FiniteDimensional k K] [IsGalois k K]

/-- In a Cartesian coefficient change of an embedded scheme, a split
Cartier union of disjoint projective lines descends whenever the labelled
lines are permuted by every coefficient automorphism. -/
theorem exists_primeSurfaceLineIdeal {X Y : Scheme}
    {i : X ⟶ polynomialP3 (.of k)} {iK : Y ⟶ polynomialP3 (.of K)}
    [IsClosedImmersion iK] {g : Y ⟶ X}
    (h : IsPullback iK g (modRed (algebraMap k K)) i)
    (L : α → LineFrame K) (P : ∀ a, (L a).UnitMinor)
    (perm : Gal(K/k) → α ≃ α)
    (hperm : ∀ σ a, (L a).map σ.toRingHom = L (perm σ a))
    (l : ∀ _a : α, polynomialP1 (.of K) ⟶ Y)
    [∀ a, IsClosedImmersion (l a)]
    (hl : ∀ a, l a ≫ iK = (P a).embedding)
    (hdisj : Pairwise fun a b => Disjoint (Set.range (l a)) (Set.range (l b)))
    (hCartier : IsEffectiveCartierDivisor (productLineIdeal l)) :
    ∃ I : X.IdealSheafData, IsEffectiveCartierDivisor I ∧
      I.comap g = productLineIdeal l := by
  have hdisjAmbient : Pairwise fun a b => Disjoint (Set.range (P a).embedding)
      (Set.range (P b).embedding) := by
    intro a b hab
    rw [← hl a, ← hl b]
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact Set.disjoint_left.mp (hdisj hab) ⟨x, rfl⟩
      ⟨y, iK.isClosedEmbedding.injective hy⟩
  obtain ⟨J, _, hJ⟩ := exists_primeAmbientLineIdeal L P perm hperm hdisjAmbient
  have hrel : (productLineIdeal l).map iK = productLineIdeal (fun a => (P a).embedding) := by
    rw [map_productLineIdeal_of_disjoint iK l hdisj]
    exact Finset.prod_congr rfl fun a _ => congrArg Scheme.Hom.ker (hl a)
  let I := J.comap i
  have hI : I.comap g = productLineIdeal l := by
    change (J.comap i).comap g = _
    rw [← Scheme.IdealSheafData.comap_comp, ← h.w, Scheme.IdealSheafData.comap_comp, hJ,
      ← hrel, Scheme.IdealSheafData.comap_map_of_isClosedImmersion]
  have hs : IsPullback g (iK ≫ projModelToSpec K 3) (i ≫ projModelToSpec k 3)
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    h.flip.paste_vert (isPullback_projModelToSpec k K 3 (algebraMap k K)).flip
  have : Etale g := MorphismProperty.of_isPullback (P := @Etale) hs.flip primeFieldExtension_etale
  have : Surjective g :=
    MorphismProperty.of_isPullback (P := @Surjective) hs.flip primeFieldExtension_surjective
  exact ⟨I, primeCartier_of_etale_surjective g I (hI.symm ▸ hCartier), hI⟩

end HartshorneC

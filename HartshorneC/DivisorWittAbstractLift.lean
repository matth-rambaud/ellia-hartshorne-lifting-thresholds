module

public import HartshorneC.DivisorWittArtinian
public import HartshorneC.SmoothDimension
public import StacksFrontier.Deformation.Examples.Geometric.SchemesUnobstructedUnconditional
public import StacksFrontier.Deformation.Examples.Geometric.SchemesDeformationCategory

/-! A smooth proper curve over a perfect field of characteristic two has an
abstract flat first Witt lift with the specified closed fibre. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Deformation Deformation.Examples

namespace HartshorneC.WittCurve

universe u

variable {k : Type u} [Field k] {C : Scheme.{u}} (p : C ⟶ Spec (.of k))

private theorem syntomic_of_smooth [Smooth p] : Syntomic p := by
  apply (HasRingHomProperty.iff_appLE (P := @Syntomic) (f := p)).mpr
  intro U V e
  have hs : (p.appLE U V e).hom.Smooth :=
    HasRingHomProperty.appLE (P := @Smooth) p inferInstance U V e
  let : Algebra Γ(Spec (.of k), U) Γ(C, V) := (p.appLE U V e).hom.toAlgebra
  let : Algebra.Smooth Γ(Spec (.of k), U) Γ(C, V) := hs.toAlgebra
  exact Algebra.Smooth.syntomic _ _

/-- Unobstructedness supplies a flat deformation of a smooth proper curve
over every Artinian local base with its prescribed residue field. -/
theorem exists_abstract_artinian_lift [IsProper p] [Nonempty C] [SmoothOfRelativeDimension 1 p]
    {Λ : Type u} [CommRing Λ] [Algebra Λ k] (B : ArtinianLocalAlgCat.{u, u, u} Λ k) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ baseSpec B) (i : C ⟶ Y),
      Flat g ∧ IsPullback i p g (residueSpecMap B) := by
  let X := Over.mk p
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  let K := residueFieldBase Λ k
  have hK : residueSpecMap K = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom (Deformation.Artin.residueMap K)) = _
    rw [residueMap_residueFieldBase]
    change Spec.map (𝟙 (CommRingCat.of k)) = _
    exact Spec.map_id (CommRingCat.of k)
  let x : SchemeDeformationCategory (Λ := Λ) (k := k) X :=
    { base := K
      scheme := C
      toBase := p
      flat := inferInstance
      specialMap := 𝟙 C
      specialCartesian := by
        rw [hK]
        change IsPullback (𝟙 C) p p (𝟙 (Spec (.of k)))
        exact IsPullback.of_horiz_isIso ⟨by simp⟩ }
  let f : B ⟶ K := isTerminal_residueFieldBase.from B
  have hsurj : Function.Surjective f.hom := by
    change Function.Surjective f.hom.toRingHom
    rw [hom_from_residueFieldBase]
    exact B.residueEquiv.surjective.comp IsLocalRing.residue_surjective
  have hdim : topologicalKrullDim C ≤ 1 := (HartshorneC.smooth_dimension 1 p).le
  have hfinite : ((p.smoothLocus : Set C)ᶜ).Finite := by
    rw [p.smoothLocus_eq_top, Opens.coe_top, Set.compl_univ]
    exact Set.finite_empty
  let : IsSeparated X.hom := inferInstanceAs (IsSeparated p)
  let : LocallyOfFiniteType X.hom := inferInstanceAs (LocallyOfFiniteType p)
  let : QuasiCompact X.hom := inferInstanceAs (QuasiCompact p)
  have hsm := isSmooth_baseProjection_schemeDeformationCategoryProjection_of_lci
    (Λ := Λ) (k := k) X hdim (syntomic_of_smooth p) hfinite
  obtain ⟨y, h, _, hh, _, _⟩ := hsm f hsurj B x f
    (inferInstanceAs ((𝟭 _).IsHomLift ((𝟭 _).map f) f))
  let : (schemeDeformationCategoryProjection (Λ := Λ) (k := k) X).IsHomLift f h := hh
  have hy : y.base = B := IsHomLift.domain_eq (schemeDeformationCategoryProjection X) f h
  subst B
  exact ⟨y.scheme, y.toBase, y.specialMap, y.flat, y.specialCartesian⟩

variable [CharP k 2] [PerfectRing k 2]

/-- An abstract flat first Witt lift of a smooth proper curve over a perfect
field of characteristic two, with the original curve as its special fibre. -/
theorem exists_abstract_witt_lift [IsProper p] [Nonempty C] [SmoothOfRelativeDimension 1 p] :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of (FirstWitt k))) (i : C ⟶ Y),
      Flat g ∧ IsPullback i p g (Spec.map (CommRingCat.ofHom (wittTwoReduction k))) := by
  let : Algebra (FirstWitt k) k := (wittTwoReduction k).toAlgebra
  let B : ArtinianLocalAlgCat.{u, u, u} (FirstWitt k) k :=
    { carrier := FirstWitt k
      residueEquiv := residueEquivOfAugmentation (Algebra.ofId (FirstWitt k) k)
        (wittTwoReduction_surjective k) }
  have hb : residueSpecMap B = Spec.map (CommRingCat.ofHom (wittTwoReduction k)) := by
    change Spec.map (CommRingCat.ofHom (Deformation.Artin.residueMap B)) = _
    congr 2
  obtain ⟨Y, g, i, hg, hi⟩ := exists_abstract_artinian_lift p B
  exact ⟨Y, g, i, hg, hb ▸ hi⟩

#print axioms exists_abstract_witt_lift

end HartshorneC.WittCurve

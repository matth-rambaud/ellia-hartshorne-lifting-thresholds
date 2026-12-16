module

public import HartshorneC.DivisorOddDerivativeRank
public import HartshorneC.IncidenceOddProjectionPairs

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing
open Stacks.ProjectiveFromSections Stacks.ImmersionEvaluationSurjective
open Stacks.TwistPullbackPinned Stacks.SectionsToProjectiveSpace

namespace HartshorneC

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

attribute [local instance] MvPolynomial.gradedAlgebra

/-- If the germs of the ratios, centered at their values at a closed point,
generate the maximal ideal, the induced projective morphism is unramified. -/
theorem unramifiedAt_projectionOfSections_of_span_centered_ratios {k : Type} [Field k] [IsAlgClosed k]
    {X : Scheme} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    {L : X.Modules} [Stacks.Ample.IsInvertibleModule X L] (s : Fin 4 → Γ(L, ⊤))
    (hs : GeneratesStalks s) [LocallyOfFiniteType (projectionOfSections f s hs)]
    (x : X) (hx : IsClosed ({x} : Set X)) (i : Fin 4) (hi : x ∈ nvCover s i)
    (c : {j : Fin 4 // j ≠ i} → k)
    (hspan : Ideal.span (Set.range fun j : {j : Fin 4 // j ≠ i} =>
      (X.presheaf.germ (nvCover s i) x hi).hom (ratio s i j.val) - baseGerm f x (c j)) =
        maximalIdeal (X.presheaf.stalk x)) :
    UnramifiedAt (projectionOfSections f s hs) x := by
  let F := projectionOfSections f s hs
  let π := (projectionSpaceIso (.of k)).hom ≫ projectiveSpaceOver.toIntegralAtUniverse 3 (Spec (.of k))
  let g := F ≫ π
  have hFg : g = toProjectiveSpaceAtUniverse s hs := by
    simp [F, π, g, projectionOfSections]
  let W := Proj.basicOpen (coordGrading 3) (MvPolynomial.X i)
  have hpin : (nvCover s i).ι ≫ g = chartHom s i := by rw [hFg]; exact ι_toProjectiveSpaceAtUniverse s hs i
  have hpre : nvCover s i ≤ g ⁻¹ᵁ W := nvCover_le_preimage_basicOpen s g i hpin
  have hgx : g x ∈ W := hpre hi
  have hA : Ideal.map (F.stalkMap x).hom (maximalIdeal ((P3 (.of k)).presheaf.stalk (F x))) =
      maximalIdeal (X.presheaf.stalk x) := by
    refine le_antisymm (by rw [Ideal.map_le_iff_le_comap, maximalIdeal_comap]) ?_
    rw [← hspan, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    let a : Γ(projectiveSpaceAtUniverse 3, W) :=
      (Proj.awayToSection (coordGrading 3) (MvPolynomial.X i)).hom (coordFrac i j.val)
    have hratio := appLE_coordFrac_chart s g i j.val hpin
    change g.appLE W (nvCover s i) hpre a = ratio s i j.val at hratio
    let r := (projectiveSpaceAtUniverse 3).presheaf.germ W (g x) hgx a
    have hr : (g.stalkMap x).hom r =
        (X.presheaf.germ (nvCover s i) x hi).hom (ratio s i j.val) := by
      exact (germ_appLE g hpre x hi hgx a).symm.trans (congrArg _ hratio)
    let q := structureMap (.of k)
    have hbase : (F.stalkMap x).hom (baseGerm q (F x) (c j)) = baseGerm f x (c j) := by
      have hh := F.germ_stalkMap_apply ⊤ x trivial (q.appTop ((Scheme.ΓSpecIso (.of k)).inv (c j)))
      change (F.stalkMap x).hom (baseGerm q (F x) (c j)) = _ at hh
      rw [← projectionOfSections_structure f s hs]
      exact hh.trans (by simp only [baseGerm, RingHom.comp_apply, Scheme.Hom.comp_appTop,
        ConcreteCategory.comp_apply]; rfl)
    let r' := (π.stalkMap (F x)).hom r - baseGerm q (F x) (c j)
    have hr' : (F.stalkMap x).hom r' =
      (X.presheaf.germ (nvCover s i) x hi).hom (ratio s i j.val) - baseGerm f x (c j) := by
      rw [show r' = _ from rfl, map_sub, hbase, ← hr]
      change _ = (F ≫ π).stalkMap x r - _
      rw [Scheme.Hom.stalkMap_comp F π x, ConcreteCategory.comp_apply]
      rfl
    have hrg : r' ∈ maximalIdeal ((P3 (.of k)).presheaf.stalk (F x)) := by
      rw [← maximalIdeal_comap (F.stalkMap x).hom, Ideal.mem_comap, hr', ← hspan]
      exact Ideal.subset_span ⟨j, rfl⟩
    change (X.presheaf.germ (nvCover s i) x hi).hom (ratio s i j.val) - baseGerm f x (c j) ∈ _
    rw [← hr']
    exact Ideal.mem_map_of_mem _ hrg
  have hcomp : LocallyOfFiniteType (F ≫ structureMap (.of k)) := by
    rw [projectionOfSections_structure f s hs]
    infer_instance
  have hres : IsIso (F.residueFieldMap x) :=
    isIso_residueFieldMap_of_isClosed F (structureMap (.of k)) x hx
  let : Algebra ((P3 (.of k)).residueField (F x)) (X.residueField x) :=
    (F.residueFieldMap x).hom.toAlgebra
  have hb : Function.Bijective (F.residueFieldMap x).hom :=
    ConcreteCategory.bijective_of_isIso (F.residueFieldMap x)
  have hfin : Module.Finite ((P3 (.of k)).residueField (F x)) (X.residueField x) :=
    Module.Finite.of_surjective (Algebra.linearMap _ _) hb.surjective
  have hsep : Algebra.IsSeparable ((P3 (.of k)).residueField (F x)) (X.residueField x) :=
    Algebra.IsSeparable.of_bijective_algebraMap hb
  have hB : letI := (F.residueFieldMap x).hom.toAlgebra
      Module.Finite ((P3 (.of k)).residueField (F x)) (X.residueField x) ∧
      Algebra.IsSeparable ((P3 (.of k)).residueField (F x)) (X.residueField x) := ⟨hfin, hsep⟩
  exact ((unramifiedAt_tfae F x).out 7 1).1 (And.intro hA hB)


/-- A nonzero determinant for two chart ratio differentials implies
unramifiedness at the point. -/
theorem unramifiedAt_projectionOfSections_of_ratio_det {k : Type} [Field k] [IsAlgClosed k]
    {X : Scheme} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [IsLocallyNoetherian X]
    {L : X.Modules} [Stacks.Ample.IsInvertibleModule X L] (s : Fin 4 → Γ(L, ⊤))
    (hs : GeneratesStalks s) [LocallyOfFiniteType (projectionOfSections f s hs)]
    (x : X) (hx : IsClosed ({x} : Set X)) (i : Fin 4) (hi : x ∈ nvCover s i)
    (j l : {j : Fin 4 // j ≠ i})
    (b : Module.Basis (Fin 2) (ResidueField (X.presheaf.stalk x)) (CotangentSpace (X.presheaf.stalk x)))
    (hdet :
      letI : Algebra k (X.presheaf.stalk x) := (baseGerm f x).toAlgebra
      let e := closedPointResidueEquiv f x hx
      let u := fun z : {z : Fin 4 // z ≠ i} =>
        (X.presheaf.germ (nvCover s i) x hi).hom (ratio s i z.val)
      let v := b.equivFun (centeredCotangent e (u j))
      let w := b.equivFun (centeredCotangent e (u l))
      v 0 * w 1 - v 1 * w 0 ≠ 0) :
    UnramifiedAt (projectionOfSections f s hs) x := by
  let : Algebra k (X.presheaf.stalk x) := (baseGerm f x).toAlgebra
  let e := closedPointResidueEquiv f x hx
  let u := fun z : {z : Fin 4 // z ≠ i} =>
    (X.presheaf.germ (nvCover s i) x hi).hom (ratio s i z.val)
  exact unramifiedAt_projectionOfSections_of_span_centered_ratios f s hs x hx i hi
    (fun z => e.symm (residue _ (u z)))
    (ideal_span_centeredLocalValue_eq_maximalIdeal_of_det e b u j l hdet)

open Stacks.Ample Stacks.InvertibleStalk

/-- The projective morphism is unramified where two local section
differentials in a common nonvanishing frame have nonzero determinant. -/
theorem unramifiedAt_projectionOfSections_of_sectionCotangent_det
    {k : Type} [Field k] [IsAlgClosed k]
    {X : Scheme} (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 f]
    {L : X.Modules} [IsInvertibleModule X L] (s : Fin 4 → Γ(L, ⊤))
    (hs : GeneratesStalks s) [LocallyOfFiniteType (projectionOfSections f s hs)]
    (x : X) (hx : IsClosed ({x} : Set X)) (i : Fin 4) (hi : x ∈ nvCover s i)
    (j l : {j : Fin 4 // j ≠ i})
    (hdet :
      letI : Algebra k (X.presheaf.stalk x) := (baseGerm f x).toAlgebra
      let v := sectionCotangentCoordinates f hx hi (s j.val)
      let w := sectionCotangentCoordinates f hx hi (s l.val)
      v 0 * w 1 - v 1 * w 0 ≠ 0) :
    UnramifiedAt (projectionOfSections f s hs) x := by
  let : Algebra k (X.presheaf.stalk x) := (baseGerm f x).toAlgebra
  let : Smooth f := SmoothOfRelativeDimension.smooth 2 _
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let b := closedPointCotangentBasis f x hx
  have he (z : Fin 4) :
      stalkCoord L hi (s z) = (X.presheaf.germ (nvCover s i) x hi).hom (ratio s i z) :=
    stalkCoord_eq_of_smul_Γgerm hi (germ_ratio_smul_Γgerm s i z hi)
  apply unramifiedAt_projectionOfSections_of_ratio_det f s hs x hx i hi j l b
  let e := closedPointResidueEquiv f x hx
  change b.equivFun (centeredCotangent e ((X.presheaf.germ (nvCover s i) x hi).hom (ratio s i j.val))) 0 *
      b.equivFun (centeredCotangent e ((X.presheaf.germ (nvCover s i) x hi).hom (ratio s i l.val))) 1 -
    b.equivFun (centeredCotangent e ((X.presheaf.germ (nvCover s i) x hi).hom (ratio s i j.val))) 1 *
      b.equivFun (centeredCotangent e ((X.presheaf.germ (nvCover s i) x hi).hom (ratio s i l.val))) 0 ≠ 0
  rw [← he j.val, ← he l.val]
  exact hdet

#print axioms unramifiedAt_projectionOfSections_of_sectionCotangent_det
#print axioms unramifiedAt_projectionOfSections_of_ratio_det
#print axioms unramifiedAt_projectionOfSections_of_span_centered_ratios

end HartshorneC

module

public import HartshorneC.OddBaseCartier
public import HartshorneC.OddProjectiveSection
public import HartshorneC.IncidenceOddConormal

/-! Transferring a line-bundle obstruction to a projected curve in projective three-space. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Divisors

namespace HartshorneC.OddSplit

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- A section of the special conormal comparison suffices. No lift of
the curve inside the fixed surface is assumed. -/
theorem no_flat_projected_lift_of_split
    {A k : Type} [CommRing A] [Field k] [Subsingleton (Spec (CommRingCat.of A))]
    {red : A →+* k} {X X₀ : Scheme} {f : X ⟶ Spec (.of A)}
    {f₀ : X₀ ⟶ Spec (.of k)} {r : X₀ ⟶ X}
    (h : IsPullback r f₀ f (Spec.map (CommRingCat.ofHom red)))
    (hq : Function.Surjective red) (hsq : RingHom.ker red ^ 2 = ⊥)
    [Flat f] [LocallyOfFinitePresentation f]
    {L : X₀.Modules}
    (hn : ¬ ∃ M : X.Modules, SheafOfModules.IsInvertible _ _ M ∧
      Nonempty ((Scheme.Modules.pullback r).obj M ≅ L))
    (D : X₀.IdealSheafData) (hD : IsEffectiveCartierDivisor D)
    (e : invertibleSheaf' D ≅ L)
    (F : X ⟶ P3 (.of A)) (F₀ : X₀ ⟶ P3 (.of k))
    (hF : r ≫ F = F₀ ≫ ambientMap (CommRingCat.ofHom red))
    (j : D.subscheme ⟶ P3 (.of k)) [IsClosedImmersion j]
    (hj : D.subschemeι ≫ F₀ = j)
    (s : closedConormal D.subschemeι ⟶ closedConormal j)
    (hs : s ≫ ((Scheme.Modules.pullbackId D.subscheme).inv.app _ ≫
      closedConormalSquareMap D.subschemeι j (𝟙 _) F₀
        (hj.trans (Category.id_comp _).symm)) = 𝟙 _) :
    ¬ HasFlatEmbeddedLift j (CommRingCat.ofHom red) := by
  intro hl
  have : IsClosedImmersion r := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    h.flip (IsClosedImmersion.spec_of_surjective _ hq)
  let q := CommRingCat.ofHom red
  have : IsClosedImmersion (ambientMap q) := closed_specialization hq
  obtain ⟨a, ha⟩ := section_of_flat_embedded_lift hq j hl
  obtain ⟨b, hb⟩ := exists_section_closedConormalSquareMap_toImage D.subschemeι j F₀ hj s hs
  obtain ⟨σ, hσ⟩ := exists_intrinsicConormalReduction_section_of_ambient_morphism
    r (ambientMap q) D j.ker j.toImage F₀ F (hj.trans j.toImage_imageι.symm) hF a ha b hb
  exact hn (lineLift_of_special_section h hq hsq D hD σ hσ e)

#print axioms no_flat_projected_lift_of_split

end HartshorneC.OddSplit

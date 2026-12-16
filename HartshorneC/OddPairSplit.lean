module
public import HartshorneC.OddPairTwist
public import HartshorneC.OddHighProjection

/-! A projection with reduced ramification and controlled double locus
produces a smooth integral embedded member with split conormal comparison,
provided the connection jets have the indicated restriction property. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open AlgebraicGeometry.Scheme.Hom TopologicalSpace Stacks.Divisors Stacks.Ample
open Stacks.ConormalSequenceRight Stacks.SectionsVanishingOnSubscheme
open Stacks.AlgebraicGeometry.HyperplaneTwistSequence (twistModule)
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {k : Type} [Field k] [IsAlgClosed k] {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
  (f : X ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 2 f]

def HorizontalSections (I : X.IdealSheafData) : Prop :=
  ∀ (L : X.Modules) [hL : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (nabla : ModuleConnection f L),
    let B := I ^ 2
    ∃ t : Γ((Scheme.Modules.pullback B.subschemeι).obj L, ⊤),
      (∀ y : B.subscheme, y ∈ nonvanishingLocus _ t) ∧
      ∀ s : Γ(L, ⊤), s ≠ 0 → pullbackGlobalSections B.subschemeι L s = t →
        let D := AlgebraicGeometry.zeroScheme X L s
        ∃ (hD : IsEffectiveCartierDivisor D) (e : invertibleSheaf' D ≅ L),
          (Scheme.Modules.pullback I.subschemeι).map
            (PinchOdd.cartierEquationDifferential f D L nabla e.symm) = 0

theorem exists_split_embedded_member [HasExt.{0} X.Modules]
    (F : X ⟶ P3 (.of k)) [IsFinite F] (hF : F ≫ structureMap (.of k) = f)
    (hdim : topologicalKrullDim (projectionPairOpen F).toScheme ≤ 1)
    [(cokernel (projectionDifferential F (structureMap (.of k)))).IsCoherent]
    (I : X.IdealSheafData)
    (hle : I ≤ annihilatorIdeal (cokernel (projectionDifferential F (structureMap (.of k)))))
    (hfin : (I.support : Set X).Finite) (hclosed : ∀ z ∈ I.support, IsClosed ({z} : Set X))
    (hjets : HorizontalSections f I)
    (A H : X.Modules) [IsInvertibleModule X A] [IsInvertibleModule X H]
    (hH : Scheme.Modules.IsAmple X H) (p : ℕ) (hp : 0 < p) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let L := twistModule X H A ((p * n : ℕ) : ℤ)
      letI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
        IncidenceGraphTwist.isInvertible_twistModule H A _
      ∀ _ : ModuleConnection f L, ∃ D : X.IdealSheafData, IsEffectiveCartierDivisor D ∧
        Nonempty (invertibleSheaf' D ≅ L) ∧ IsIntegral D.subscheme ∧
        SmoothOfRelativeDimension 1 (D.subschemeι ≫ f) ∧ IsClosedImmersion (D.subschemeι ≫ F) ∧
        ∃ σ : closedConormal D.subschemeι ⟶ closedConormal (D.subschemeι ≫ F),
          σ ≫ specialConormalComparison D.subschemeι (D.subschemeι ≫ F) F rfl = 𝟙 _ := by
  subst f
  let g := structureMap (.of k)
  have : LocallyOfFiniteType g := by
    unfold g
    rw [← projectiveModelIso_hom_structure,
      ← Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec]
    let := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff (CommRingCat.of k) 3
    infer_instance
  let q := F ≫ g
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace q
  have hd : topologicalKrullDim X = 2 := smooth_dimension 2 q
  have hx : ¬ closedPoints X ⊆ I.support := by
    intro h
    have := JacobsonSpace.discreteTopology (hfin.subset h)
    have ht := topologicalKrullDim_zero_of_discreteTopology X
    rw [hd] at ht
    norm_num at ht
  obtain ⟨x,hxc,hxI⟩ := Set.not_subset.mp hx
  let d := projectionDifferential F g
  have : (kernel d).IsCoherent :=
    (differential_kernel_cokernel_isCoherent F q g (by simp [q])).1
  have hb : SheafOfModules.supp (cokernel d) ⊆ I.support := by
    rw [supp_eq_support_annihilatorIdeal]
    exact Scheme.IdealSheafData.support_antitone hle
  have he : (I ^ 2).support = I.support := Scheme.IdealSheafData.support_pow I 2 (by decide)
  obtain ⟨N,hN⟩ := high_embedded_twist q (I ^ 2) (by rwa [he]) (by rwa [he])
    x hxc (by rwa [he]) F rfl (by rwa [he]) hdim A H hH p hp
  obtain ⟨M,hM⟩ := exists_subsingleton_ext_unit_idealTensor_twist q (kernel d) A H hH p hp
  refine ⟨max N M, fun n hn => ?_⟩
  dsimp only
  intro nabla
  have : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property (twistModule X H A ((p * n : ℕ) : ℤ)) := IncidenceGraphTwist.isInvertible_twistModule H A _
  obtain ⟨t,ht,hts⟩ := hjets _ nabla
  obtain ⟨s,hs,hst,hi,hsm,hcl⟩ := hN n (by omega) t ht
  obtain ⟨hD,⟨e,hjet⟩⟩ := hts s hs hst
  let D := AlgebraicGeometry.zeroScheme X _ s
  have hrel := (smoothGeomIntegral_curve_of_cartier q hd D hD).1
  exact ⟨D,hD,⟨e⟩,hi,hrel,hcl,split_of_jets F g D _ nabla e _ rfl hsm I hle hjet
    (hM n (by omega))⟩

#print axioms exists_split_embedded_member
end HartshorneC.OddSplit

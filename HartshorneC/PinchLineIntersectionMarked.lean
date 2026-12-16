module

public import HartshorneC.PinchLineIntersectionEdge
public import HartshorneC.MarkedLines
public import HartshorneC.IncidenceBertiniIntersectionBaseChange
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension
public import StacksFrontier.AlgebraicGeometry.Picard.DiagonalFibreDivisor
public import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Divisors Stacks.ProjectiveCohomology

namespace HartshorneC

/-- A rational point on polynomial projective one-space is an effective
Cartier divisor. -/
theorem cartier_of_rationalPoint_polynomialP1 {K : Type} [Field K]
    (a : Spec (.of K) ⟶ polynomialP1 (.of K))
    (ha : a ≫ projModelToSpec K 1 = 𝟙 _) : IsEffectiveCartierDivisor a.ker := by
  have : SmoothOfRelativeDimension 1 (projModelToSpec K 1) := by
    rw [← projToSpecCoeff_eq_projModelToSpec]
    exact Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff K 1
  exact Stacks.Hilbert.isEffectiveCartierDivisor_ker_section (f := projModelToSpec K 1) a ha

namespace Configuration

/-- A pair of split divisors on one lifted surface yields the marked line
lifts, with sections at each of its reduced rational special crossings. -/
def markedLines_of_cartier_line_decompositions
    {R k K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field k] [Field K]
    {p : ℕ} {ι : ZMod p →+* k} (D : Configuration ι) (η : k →+* K)
    {π : R} (hπ : Irreducible π) {n : ℕ} (hn : 0 < n) {ρ : R →+* K}
    (hρ : Function.Surjective ρ) (hr : ρ π = 0)
    {S X X₀ Y Y₀ : Scheme}
    (g : S ⟶ polynomialP3 (.of (Trunc π n))) [Mono g]
    (i : X ⟶ S) (j : Y ⟶ S) [IsClosedImmersion j]
    {u : X₀ ⟶ X} {v : Y₀ ⟶ Y} {e : Option (PrimePoint p) → (polynomialP1 (.of K) ⟶ X₀)}
    {f : (Bool ⊕ PrimeLine p) → (polynomialP1 (.of K) ⟶ Y₀)}
    (left : ProjectiveLineDecomposition (truncRed ρ hr hn) (fun a => (D.leftLine a).map η) (i ≫ g) u e)
    (right : ProjectiveLineDecomposition (truncRed ρ hr hn) (fun b => (D.rightLine b).map η) (j ≫ g) v f)
    (hCartierRight : IsEffectiveCartierDivisor j.ker) :
    D.MarkedLines η (truncRed ρ hr hn) := by
  refine ⟨fun a => (left.component a).lift, fun b => (right.component b).lift, ?_⟩
  intro a b hab
  let P := left.component a
  let Q := right.component b
  obtain ⟨s, t, hs, hbase⟩ := D.exists_node_isPullback_map η ⟨(a, b), hab⟩
    P.lift.minor Q.lift.minor (𝟙 _) P.lift.minor.embedding Q.lift.minor.embedding
      (by simp) (by simp)
  simp only [Category.id_comp] at hbase
  have hpoint : IsEffectiveCartierDivisor s.ker := by
    apply cartier_of_rationalPoint_polynomialP1
    rwa [← P.lift.minor.embedding_structure]
  exact P.lift.hasCommonSection_of_Cartier_crossing hπ hn hρ hr Q.lift g
    (P.toDivisor ≫ i) (Q.toDivisor ≫ j)
    ((Category.assoc ..).trans P.inclusion_eq) ((Category.assoc ..).trans Q.inclusion_eq)
    (cartier_of_clopen_component Q.toDivisor j hCartierRight) s t hs hbase hpoint

/-- Two relative Cartier divisors that specialize to the disjoint line
families give the marked line lifts of the entire configuration. -/
def markedLines_of_relativeCartier_divisors
    {R k K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field k] [Field K]
    {p : ℕ} {ι : ZMod p →+* k} (D : Configuration ι) (η : k →+* K)
    {π : R} (hπ : Irreducible π) {n : ℕ} (hn : 0 < n) {ρ : R →+* K}
    (hρ : Function.Surjective ρ) (hr : ρ π = 0)
    {S X₀ Y₀ : Scheme} (g : S ⟶ polynomialP3 (.of (Trunc π n))) [IsClosedImmersion g]
    (I J : S.IdealSheafData)
    (hI : IsRelativeEffectiveCartierDivisor (g ≫ projModelToSpec (Trunc π n) 3) I)
    (hJ : IsRelativeEffectiveCartierDivisor (g ≫ projModelToSpec (Trunc π n) 3) J)
    {i₀ : X₀ ⟶ polynomialP3 (.of K)} {j₀ : Y₀ ⟶ polynomialP3 (.of K)}
    {u : X₀ ⟶ I.subscheme} {v : Y₀ ⟶ J.subscheme}
    (hleft : IsPullback u i₀ (I.subschemeι ≫ g) (modRed (truncRed ρ hr hn)))
    (hright : IsPullback v j₀ (J.subschemeι ≫ g) (modRed (truncRed ρ hr hn)))
    (e : Option (PrimePoint p) → (polynomialP1 (.of K) ⟶ X₀))
    (f : (Bool ⊕ PrimeLine p) → (polynomialP1 (.of K) ⟶ Y₀))
    [∀ a, IsOpenImmersion (e a)] [∀ b, IsOpenImmersion (f b)]
    (he : ∀ a, e a ≫ i₀ = (D.leftUnitMinor η a).embedding)
    (hf : ∀ b, f b ≫ j₀ = (D.rightUnitMinor η b).embedding)
    (heCover : Stacks.Chow.IsClopenDecomposition fun a ↦ (e a).opensRange)
    (hfCover : Stacks.Chow.IsClopenDecomposition fun b ↦ (f b).opensRange) :
    D.MarkedLines η (truncRed ρ hr hn) := by
  have : Flat ((I.subschemeι ≫ g) ≫ projModelToSpec (Trunc π n) 3) := by
    rw [Category.assoc]
    exact hI.2
  have : Flat ((J.subschemeι ≫ g) ≫ projModelToSpec (Trunc π n) 3) := by
    rw [Category.assoc]
    exact hJ.2
  let left := splitProjectiveLineDecomposition_trunc hπ hn hρ hr hleft (D.leftUnitMinor η) e he heCover
  let right := splitProjectiveLineDecomposition_trunc hπ hn hρ hr hright (D.rightUnitMinor η) f hf hfCover
  refine D.markedLines_of_cartier_line_decompositions η hπ hn hρ hr g
    I.subschemeι J.subschemeι left right ?_
  rw [Scheme.IdealSheafData.ker_subschemeι]
  exact hJ.1

#print axioms markedLines_of_cartier_line_decompositions
#print axioms markedLines_of_relativeCartier_divisors

end Configuration

end HartshorneC

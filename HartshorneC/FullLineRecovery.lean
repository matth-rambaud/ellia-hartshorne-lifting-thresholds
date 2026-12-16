module

public import HartshorneC.FullConfiguration
public import HartshorneC.PinchLineSpecialUnionBaseChange

/-! Two relative Cartier branches yield lifts of every line and every crossing in the arrangement. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Divisors Stacks.ProjectiveCohomology

namespace HartshorneC.Full.Configuration

section LiftData

variable {σ : Shape} {k K R A : Type} [Field k] [Field K] [CommRing R] [CommRing A]
    (D : Configuration σ k) (η : k →+* K)

/-- Each component is flat with its specified embedded special fibre.
Only the marked intersections are required to have common sections. -/
structure LineLifts (s : A →+* K) where
  left : ∀ i, ProjectiveLineLift s ((D.leftLine i).map η)
  right : ∀ L, ProjectiveLineLift s ((D.rightLine L).map η)
  crossing : ∀ i L, σ.edge i L → (left i).HasCommonSection (right L)

end LiftData

/-- A pair of split divisors on one lifted surface yields the marked line
lifts, with sections at each of its reduced rational special crossings. -/
def lineLifts_of_cartier_line_decompositions
    {R k K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field k] [Field K]
    {σ : Shape} (D : Configuration σ k) (η : k →+* K)
    {π : R} (hπ : Irreducible π) {n : ℕ} (hn : 0 < n) {ρ : R →+* K}
    (hρ : Function.Surjective ρ) (hr : ρ π = 0)
    {S X X₀ Y Y₀ : Scheme}
    (g : S ⟶ polynomialP3 (.of (Trunc π n))) [Mono g]
    (i : X ⟶ S) (j : Y ⟶ S) [IsClosedImmersion j]
    {u : X₀ ⟶ X} {v : Y₀ ⟶ Y} {e : σ.Left → (polynomialP1 (.of K) ⟶ X₀)}
    {f : (σ.Right) → (polynomialP1 (.of K) ⟶ Y₀)}
    (left : ProjectiveLineDecomposition (truncRed ρ hr hn) (fun a => (D.leftLine a).map η) (i ≫ g) u e)
    (right : ProjectiveLineDecomposition (truncRed ρ hr hn) (fun b => (D.rightLine b).map η) (j ≫ g) v f)
    (hCartierRight : IsEffectiveCartierDivisor j.ker) :
    D.LineLifts η (truncRed ρ hr hn) := by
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
def lineLifts_of_relativeCartier_divisors
    {R k K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field k] [Field K]
    {σ : Shape} (D : Configuration σ k) (η : k →+* K)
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
    (e : σ.Left → (polynomialP1 (.of K) ⟶ X₀))
    (f : (σ.Right) → (polynomialP1 (.of K) ⟶ Y₀))
    [∀ a, IsOpenImmersion (e a)] [∀ b, IsOpenImmersion (f b)]
    (he : ∀ a, e a ≫ i₀ = (D.leftUnitMinor η a).embedding)
    (hf : ∀ b, f b ≫ j₀ = (D.rightUnitMinor η b).embedding)
    (heCover : Stacks.Chow.IsClopenDecomposition fun a ↦ (e a).opensRange)
    (hfCover : Stacks.Chow.IsClopenDecomposition fun b ↦ (f b).opensRange) :
    D.LineLifts η (truncRed ρ hr hn) := by
  have : Flat ((I.subschemeι ≫ g) ≫ projModelToSpec (Trunc π n) 3) := by
    rw [Category.assoc]
    exact hI.2
  have : Flat ((J.subschemeι ≫ g) ≫ projModelToSpec (Trunc π n) 3) := by
    rw [Category.assoc]
    exact hJ.2
  let left := splitProjectiveLineDecomposition_trunc hπ hn hρ hr hleft (D.leftUnitMinor η) e he heCover
  let right := splitProjectiveLineDecomposition_trunc hπ hn hρ hr hright (D.rightUnitMinor η) f hf hfCover
  refine D.lineLifts_of_cartier_line_decompositions η hπ hn hρ hr g
    I.subschemeι J.subschemeι left right ?_
  rw [Scheme.IdealSheafData.ker_subschemeι]
  exact hJ.1

section FromRelativeDivisors

variable {R k K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field k] [Field K]
    {σ : Shape} (D : Configuration σ k) (η : k →+* K)

theorem lineLifts_of_relative_divisors
    {π : R} (hπ : Irreducible π) {n : ℕ} (hn : 0 < n) {ρ : R →+* K}
    (hρ : Function.Surjective ρ) (hr : ρ π = 0)
    {S S₀ : Scheme} (g : S ⟶ polynomialP3 (.of (Trunc π n))) [IsClosedImmersion g]
    (g₀ : S₀ ⟶ polynomialP3 (.of K)) (s : S₀ ⟶ S)
    (hc : IsPullback s g₀ g (modRed (truncRed ρ hr hn)))
    (A B : S₀.IdealSheafData)
    (left : LineComponents g₀ A (D.leftUnitMinor η))
    (right : LineComponents g₀ B (D.rightUnitMinor η))
    (I J : S.IdealSheafData)
    (hI : IsRelativeEffectiveCartierDivisor (g ≫ projModelToSpec (Trunc π n) 3) I)
    (hJ : IsRelativeEffectiveCartierDivisor (g ≫ projModelToSpec (Trunc π n) 3) J)
    (hi : I.comap s = A) (hj : J.comap s = B) :
    Nonempty (D.LineLifts η (truncRed ρ hr hn)) := by
  obtain ⟨u, hleft⟩ := subscheme_cartesian hc I A hi
  obtain ⟨v, hright⟩ := subscheme_cartesian hc J B hj
  exact ⟨D.lineLifts_of_relativeCartier_divisors η hπ hn hρ hr g I J hI hJ
      hleft hright left.line right.line left.hom right.hom left.cover right.cover⟩

end FromRelativeDivisors

#print axioms lineLifts_of_relative_divisors

end HartshorneC.Full.Configuration

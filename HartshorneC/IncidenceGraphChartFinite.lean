module

public import HartshorneC.IncidenceGraphChartSpec
public import HartshorneC.IncidenceLegendreAffineFrobenius
public import HartshorneC.OddGraphWitt

/-! The two coordinate differences defining the Frobenius graph on the product of the finite charts. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HartshorneC.IncidenceLegendre HartshorneC.OddGraph
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass (algebraMap_coordinateRing)
open scoped Polynomial TensorProduct

namespace HartshorneC.IncidenceGraphChart

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (param : k)

/-- The product of the two finite charts is an affine open. -/
abbrev finiteProductOpen : (product param (frobenius k p param)).affineOpens :=
  productSpecOpen (family param).map (family (frobenius k p param)).map
    (affineChart param) (affineChart (frobenius k p param))
    (affineChart_projection param) (affineChart_projection (frobenius k p param))

/-- Its section ring is the tensor product of the two Legendre affine rings. -/
def finiteProductRingIso : Γ(product param (frobenius k p param), (finiteProductOpen p param).val) ≅
    CommRingCat.of (affineRing param ⊗[k] affineRing (frobenius k p param)) :=
  productSpecRingIso (family param).map (family (frobenius k p param)).map
    (affineChart param) (affineChart (frobenius k p param))
    (affineChart_projection param) (affineChart_projection (frobenius k p param))

/-- A function from the first affine factor, read on the product chart. -/
def finiteProductLeft (a : affineRing param) :
    Γ(product param (frobenius k p param), (finiteProductOpen p param).val) :=
  (finiteProductRingIso p param).inv (leftMap k _ _ a)

/-- A function from the second affine factor, read on the product chart. -/
def finiteProductRight (a : affineRing (frobenius k p param)) :
    Γ(product param (frobenius k p param), (finiteProductOpen p param).val) :=
  (finiteProductRingIso p param).inv (rightMap k _ _ a)

private def affineGenerators (q : k) : Fin 2 → affineRing q :=
  Fin.cases (affineX q) (fun _ => affineY q)

private theorem affineGenerators_ext (q : k) {T : CommRingCat.{u}} {f g : affineRing q ⟶ T}
    (hC : algMap k (affineRing q) ≫ f = algMap k (affineRing q) ≫ g)
    (hxy : ∀ n, f (affineGenerators q n) = g (affineGenerators q n)) : f = g := by
  apply CommRingCat.hom_ext
  refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun a => ?_) (hxy 0)) (hxy 1)
  change f (AdjoinRoot.of _ (Polynomial.C a)) = g (AdjoinRoot.of _ (Polynomial.C a))
  have he : algebraMap k (curve q).toAffine.CoordinateRing a =
      AdjoinRoot.of (curve q).toAffine.polynomial (Polynomial.C a) := by
    rw [algebraMap_coordinateRing, AdjoinRoot.mk_C]
  rw [← he]
  exact ConcreteCategory.congr_hom hC a

/-- The actual closed graph is cut out on the finite product chart by
`x₂ − x₁ᵖ` and `y₂ − y₁ᵖ`. -/
theorem relativeFrobeniusGraph_ideal_finiteProductOpen
    [IsSeparated (family (frobenius k p param)).map] :
    (relativeFrobeniusGraph p k param).ker.ideal (finiteProductOpen p param) = Ideal.span
      {finiteProductRight p param (affineX (frobenius k p param)) -
          finiteProductLeft p param (affineX param) ^ p,
       finiteProductRight p param (affineY (frobenius k p param)) -
          finiteProductLeft p param (affineY param) ^ p} := by
  have h := graph_ideal_productSpecOpen_eq_span (family param).map
    (family (frobenius k p param)).map (affineChart param) (affineChart (frobenius k p param))
    (affineChart_projection param) (affineChart_projection (frobenius k p param))
    (relativeFrobenius_projection p param) (affineFrobenius p param)
    (affineFrobenius_comp_algebraMap p param) (affineChart_relativeFrobenius p param).symm
    (affineGenerators (frobenius k p param)) (fun hC hxy => affineGenerators_ext _ hC hxy)
  refine h.trans ?_
  change Ideal.span (Set.range fun n => (finiteProductRingIso p param).inv
    (rightMap k _ _ (affineGenerators (frobenius k p param) n) -
      leftMap k _ _ (affineFrobenius p param (affineGenerators (frobenius k p param) n)))) = _
  congr 1
  have hmap (z : affineRing (frobenius k p param)) :
      (finiteProductRingIso p param).inv
          (rightMap k _ _ z - leftMap k _ _ (affineFrobenius p param z)) =
        finiteProductRight p param z - finiteProductLeft p param (affineFrobenius p param z) :=
    (finiteProductRingIso p param).inv.hom.map_sub _ _
  have hpow (z : affineRing param) : finiteProductLeft p param (z ^ p) =
      finiteProductLeft p param z ^ p := by
    simp only [finiteProductLeft, map_pow]
  ext d
  constructor
  · rintro ⟨n, rfl⟩
    simp only [hmap]
    fin_cases n
    · change finiteProductRight p param (affineX (frobenius k p param)) -
        finiteProductLeft p param (affineFrobenius p param (affineX (frobenius k p param))) ∈ _
      rw [affineFrobenius_x, hpow]
      simp
    · change finiteProductRight p param (affineY (frobenius k p param)) -
        finiteProductLeft p param (affineFrobenius p param (affineY (frobenius k p param))) ∈ _
      rw [affineFrobenius_y, hpow]
      simp
  · intro hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl
    · refine ⟨0, ?_⟩
      simp only [hmap]
      rw [show affineGenerators (frobenius k p param) 0 = affineX (frobenius k p param) from rfl,
        affineFrobenius_x, hpow]
    · refine ⟨1, ?_⟩
      simp only [hmap]
      rw [show affineGenerators (frobenius k p param) 1 = affineY (frobenius k p param) from rfl,
        affineFrobenius_y, hpow]

#print axioms relativeFrobeniusGraph_ideal_finiteProductOpen

end HartshorneC.IncidenceGraphChart

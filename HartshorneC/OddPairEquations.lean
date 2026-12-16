module

public import HartshorneC.OddPairDimension

/-! Equations of a pair incidence fibre in the two rational point charts. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Stacks.Bertini Stacks.LinearSubspace
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable (D : FamilyDivisors.{0,0}) {P : Scheme}

structure EvalChart (z : D.X) where
  U : D.X.Opens
  e : D.restrictedModule U ≅ SheafOfModules.unit U.toScheme.ringCatSheaf
  a : Spec (.of D.k) ⟶ U.toScheme
  h : (a ≫ U.ι) ≫ D.toBase = 𝟙 _
  hr : Set.range (a ≫ U.ι) = {z}

variable {D}
def EvalChart.row {z : D.X} (E : EvalChart D z) (i : D.basisIndex) : D.k :=
  (Scheme.ΓSpecIso (.of D.k)).hom (FamilyDivisors.rationalPointCoeff E.e E.a i.down)

def baseValue (p : P ⟶ Spec (.of D.k)) (c : D.k) : Γ(P, ⊤) :=
  p.appTop ((Scheme.ΓSpecIso (.of D.k)).inv c)

theorem EvalChart.coord {z : D.X} (E : EvalChart D z) (p : P ⟶ Spec (.of D.k)) :
    (AffineSpace.map D.basisIndex p).appTop (FamilyDivisors.rationalPointLinearForm E.e E.a) =
      AffineSpace.coordForm D.basisIndex (fun i => baseValue (D := D) p (E.row i)) := by
  unfold FamilyDivisors.rationalPointLinearForm AffineSpace.coordForm
  rw [map_sum]
  apply Fintype.sum_equiv (Equiv.ulift.symm)
  intro i
  rw [map_mul, AffineSpace.map_appTop_coord, mul_comm]
  congr 1
  unfold EvalChart.row baseValue
  simp only [Equiv.ulift_symm_apply]
  have h := congrArg Scheme.Hom.appTop (AffineSpace.map_over (n := D.basisIndex) p)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h
  refine (ConcreteCategory.congr_hom h (FamilyDivisors.rationalPointCoeff E.e E.a i)).trans ?_
  have he := ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of D.k)).hom_inv_id (FamilyDivisors.rationalPointCoeff E.e E.a i)
  exact congrArg (fun z => (AffineSpace D.basisIndex P ↘ P).appTop (p.appTop z)) he.symm

theorem EvalChart.vanish {t : P} (w : P ⟶ D.X) (E : EvalChart D (w t))
    (p : P ⟶ Spec (.of D.k)) (hw : w ≫ D.toBase = p)
    (y : AffineSpace D.basisIndex P) (hy : (AffineSpace D.basisIndex P ↘ P) y = t)
    (hmem : AffineSpace.map D.basisIndex w y ∈ (D.universalDivisor.support : Set _)) :
    y ∉ (AffineSpace D.basisIndex P).basicOpen
      (AffineSpace.coordForm D.basisIndex (fun i => baseValue (D := D) p (E.row i))) := by
  obtain ⟨b,hb⟩ : AffineSpace.map D.basisIndex w y ∈ Set.range D.universalDivisor.subschemeι :=
    by rw [D.universalDivisor.range_subschemeι]; exact hmem
  rw [← E.coord, ← Scheme.preimage_basicOpen_top]
  intro h
  have he : D.universalFamilyMap b = AffineSpace.map D.basisIndex p y := by
    change D.parameterBaseMap (D.universalDivisor.subschemeι b) = _
    rw [hb, ← hw, AffineSpace.map_comp]
    rfl
  have hnot := avoids_rational_point_over_rationalPointOpen D E.e E.a E.h E.hr b
    (by rw [he]; exact h)
  apply hnot
  rw [hb]
  change (AffineSpace.map D.basisIndex w ≫ (D.parameterSpace ↘ D.X)) y = _
  rw [AffineSpace.map_over]
  exact congrArg (fun z => w z) hy

#print axioms EvalChart.vanish
end HartshorneC.OddSplit

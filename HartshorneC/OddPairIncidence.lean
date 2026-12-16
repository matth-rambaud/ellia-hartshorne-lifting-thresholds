module

public import HartshorneC.OddBertiniPairs

/-! The incidence scheme of divisors containing both points of a pair. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Stacks.Bertini
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable (D : FamilyDivisors.{0,0}) {P : Scheme}

abbrev pairIdeal (u v : P ⟶ D.X) :=
  D.universalDivisor.comap (AffineSpace.map D.basisIndex u) ⊔
  D.universalDivisor.comap (AffineSpace.map D.basisIndex v)

abbrev pairToBase (u v : P ⟶ D.X) :=
  (pairIdeal D u v).subschemeι ≫ (AffineSpace D.basisIndex P ↘ P)

abbrev pairToParameter (p : P ⟶ Spec (.of D.k)) (u v : P ⟶ D.X) :=
  (pairIdeal D u v).subschemeι ≫ AffineSpace.map D.basisIndex p

theorem pair_comm (p : P ⟶ Spec (.of D.k)) (u v : P ⟶ D.X) :
    pairToParameter D p u v ≫ D.parameterBaseProjection = pairToBase D u v ≫ p := by
  unfold pairToParameter pairToBase
  rw [Category.assoc, AffineSpace.map_over, Category.assoc]

private theorem atPoint' {X Y : Scheme} {a b : X ⟶ Y} (h : a = b) (y : X) : a y = b y := by rw [h]

theorem member_support_iff (c : Fin (Module.finrank D.k D.V) → D.k)
    (z : D.parameterSpace) (q : Spec (.of D.k)) (hz : D.parameterBaseMap z = D.parameterPoint c q) :
    z ∈ D.universalDivisor.support ↔
      D.parameterProjection z ∈ (D.divisor (∑ i, c i • D.basis i)).support := by
  obtain ⟨y,rfl,_⟩ := Scheme.exists_preimage_of_isPullback (D.isPullback_fibreParameterMap D.k c) z q hz
  have he := atPoint' (D.fibreParameterMap_comp_parameterProjection D.k c) y
  change D.parameterProjection (D.fibreParameterMap D.k c y) = D.baseChangeToX D.k y at he
  rw [he]
  have h := congrArg (fun I => y ∈ (Scheme.IdealSheafData.support I : Set _))
    ((D.specializedDivisor_eq_comap D.k c).symm.trans (D.specializedDivisor_self_eq_comap c))
  rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap] at h
  exact iff_of_eq h

theorem pair_hits (p : P ⟶ Spec (.of D.k)) (u v : P ⟶ D.X)
    (hu : u ≫ D.toBase = p) (hv : v ≫ D.toBase = p)
    (c : Fin (Module.finrank D.k D.V) → D.k) (t : P)
    (h₁ : u t ∈ (D.divisor (∑ i, c i • D.basis i)).support)
    (h₂ : v t ∈ (D.divisor (∑ i, c i • D.basis i)).support) :
    ∃ (y : (pairIdeal D u v).subscheme) (q : Spec (.of D.k)),
      pairToParameter D p u v y = D.parameterPoint c q := by
  let q := Classical.arbitrary (Spec (.of D.k))
  obtain ⟨z,hz,ht⟩ := Scheme.exists_preimage_of_isPullback (AffineSpace.isPullback_map
    (n := D.basisIndex) p) (D.parameterPoint c q) t (Subsingleton.elim _ _)
  have aux (w : P ⟶ D.X) (hw : w ≫ D.toBase = p)
      (hm : w t ∈ (D.divisor (∑ i, c i • D.basis i)).support) :
      AffineSpace.map D.basisIndex w z ∈ D.universalDivisor.support := by
    have hc : AffineSpace.map D.basisIndex w ≫ D.parameterBaseMap =
        AffineSpace.map D.basisIndex p := by rw [← hw, AffineSpace.map_comp]
    apply (member_support_iff D c _ q ((atPoint' hc z).trans hz)).mpr
    have he : D.parameterProjection (AffineSpace.map D.basisIndex w z) = w t :=
      (atPoint' (AffineSpace.map_over (n := D.basisIndex) w) z).trans (congrArg (fun a => w a) ht)
    rw [← he] at hm; exact hm
  have hx : z ∈ Set.range (pairIdeal D u v).subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι, pairIdeal, Scheme.IdealSheafData.support_sup,
      Closeds.coe_inf, Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
    exact ⟨aux u hu h₁, aux v hv h₂⟩
  obtain ⟨y,hy⟩ := hx
  exact ⟨y,q, (congrArg (fun b => AffineSpace.map D.basisIndex p b) hy).trans hz⟩

#print axioms pair_hits
end HartshorneC.OddSplit

module

public import HartshorneC.OddSplitAmbient
public import HartshorneC.OddSplitFlatAmbient
public import HartshorneC.OddSplitIntrinsic

/-!
# Transfer from a flat ambient lift

The flat ambient lift supplies a section of reduction. Pulling that
section back to the divisor and using the comparison square yields the
desired relative effective Cartier lift.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Divisors

namespace HartshorneC.OddSplit

universe u

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

/-- Flatness of the ambient lift supplies a section of the intrinsic
conormal reduction on its special fibre. -/
theorem exists_intrinsicConormalReduction_section_of_flat {R : CommRingCat.{u}} {Y : Scheme.{u}}
    (g : Y ⟶ Spec R) (t : Spec R) (ht : IsClosed ({t} : Set (Spec R)))
    [IsClosedImmersion (g.fiberι t)] (J : Y.IdealSheafData) [Flat (J.subschemeι ≫ g)] :
    let r := g.fiberι t
    let E := J.comap r
    ∃ σ : closedConormal E.subschemeι ⟶ closedConormal (E.subschemeι ≫ r),
      σ ≫ intrinsicConormalReduction r E = 𝟙 _ :=
  (conormalReduction_splits_iff (g.fiberι t) (J.comap (g.fiberι t))).mp
    (exists_conormalReduction_section_of_intersection (g.fiberι t) J
      (inf_ker_fiberι_eq_mul_of_flat g t ht J))

/-- Transfer a flat ambient lift to a Cartier lift using the conormal
comparison square and a section of the comparison in the special fibre. -/
theorem exists_relativeCartier_lift_of_flat_ambient_comparison
    {R : CommRingCat.{u}} {X Y : Scheme.{u}} [Subsingleton (Spec R)]
    (f : X ⟶ Spec R) [Flat f] [LocallyOfFinitePresentation f]
    (g : Y ⟶ Spec R) (t : Spec R) [IsClosedImmersion (f.fiberι t)]
    [IsClosedImmersion (g.fiberι t)] (D : (f.fiber t).IdealSheafData)
    (hD : IsEffectiveCartierDivisor D) (ht₂ : t.asIdeal ^ 2 = ⊥)
    (J : Y.IdealSheafData) [Flat (J.subschemeι ≫ g)]
    (e : D.subscheme ⟶ (J.comap (g.fiberι t)).subscheme)
    (a : (Scheme.Modules.pullback e).obj
        (closedConormal ((J.comap (g.fiberι t)).subschemeι ≫ g.fiberι t)) ⟶
      closedConormal (D.subschemeι ≫ f.fiberι t))
    (a₀ : (Scheme.Modules.pullback e).obj (closedConormal (J.comap (g.fiberι t)).subschemeι) ⟶
      closedConormal D.subschemeι)
    (hcomp : a ≫ intrinsicConormalReduction (f.fiberι t) D =
      (Scheme.Modules.pullback e).map (intrinsicConormalReduction (g.fiberι t)
        (J.comap (g.fiberι t))) ≫ a₀)
    (s₀ : closedConormal D.subschemeι ⟶
      (Scheme.Modules.pullback e).obj (closedConormal (J.comap (g.fiberι t)).subschemeι))
    (hs₀ : s₀ ≫ a₀ = 𝟙 _) :
    ∃ D' : X.IdealSheafData,
      D'.comap (f.fiberι t) = D ∧ IsRelativeEffectiveCartierDivisor f D' := by
  have ht : IsClosed ({t} : Set (Spec R)) := by
    have hsingleton : ({t} : Set (Spec R)) = Set.univ :=
      Set.eq_univ_of_forall (fun x => Set.mem_singleton_iff.mpr (Subsingleton.elim x t))
    rw [hsingleton]
    exact isClosed_univ
  obtain ⟨s, hs⟩ := exists_intrinsicConormalReduction_section_of_flat g t ht J
  let F := Scheme.Modules.pullback e
  apply exists_relativeCartier_lift_of_ambient_comparison f t D hD
    (squareZero_fiberIdeal_of_point_squareZero f t ht ht₂) _ a a₀ hcomp (F.map s) _ s₀ hs₀
  rw [← F.map_comp, hs, F.map_id]

#print axioms exists_intrinsicConormalReduction_section_of_flat
#print axioms exists_relativeCartier_lift_of_flat_ambient_comparison

end HartshorneC.OddSplit

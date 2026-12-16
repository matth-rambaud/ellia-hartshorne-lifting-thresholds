module

public import HartshorneC.OddPairIncidence

/-! Two independent evaluations cut down the pair incidence fibre by two. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Stacks.Bertini Stacks.LinearSubspace
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable (D : FamilyDivisors.{0,0}) {P : Scheme}

theorem pair_fibre_bound (u v : P ⟶ D.X) (t : P)
    (b : Fin 2 → D.basisIndex → Γ(P, ⊤))
    (hr : Function.Surjective (coeffMap (fun i j => P.Γevaluation t (b j i))))
    (he : ∀ y : (pairIdeal D u v).subscheme, pairToBase D u v y = t →
      ∀ j, (pairIdeal D u v).subschemeι y ∉ (AffineSpace D.basisIndex P).basicOpen
        (AffineSpace.coordForm D.basisIndex (b j))) :
    topologicalKrullDim ((pairToBase D u v).fiber t) ≤
      ((Nat.card D.basisIndex - 2 : ℕ) : WithBot ℕ∞) := by
  classical
  let f := pairToBase D u v
  let i := (pairIdeal D u v).subschemeι
  let S := (f.base ⁻¹' {t} : Set _)
  have emb := i.isClosedEmbedding.isEmbedding
  have hdim := AffineSpace.topologicalKrullDim_le_finrank_ker_of_coordForm_vanishing
    D.basisIndex t hr b (fun j l => (coeffMap_single (fun i j => P.Γevaluation t (b j i)) l j).symm) (i.base '' S)
    (by rintro _ ⟨y,hy,rfl⟩; exact ⟨hy,he y hy⟩)
  rw [LinearMap.finrank_ker_eq_sub_of_surjective hr, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_fin, ← Nat.card_eq_fintype_card] at hdim
  have e := (f.fiberHomeo t).trans (emb.homeomorphImage S)
  exact (IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph).le.trans hdim

#print axioms pair_fibre_bound
end HartshorneC.OddSplit

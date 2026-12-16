module

public import HartshorneC.IncidenceBertiniIntersectionNodes
public import HartshorneC.ConfigurationMap

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open Stacks.ProjectiveCohomology

namespace HartshorneC

theorem LineFrame.UnitMinor.embedding_congr_frame {K : Type} [CommRing K] {A B : LineFrame K}
    (h : A = B) (P : A.UnitMinor) : (h ▸ P : B.UnitMinor).embedding = P.embedding := by
  subst B
  rfl

namespace Configuration

variable {p : ℕ} {k K : Type} [Field k] [Field K] {ι : ZMod p →+* k} (D : Configuration ι)

/-- Every marked node stays a rational schematic crossing after extending
the coefficient field. -/
theorem exists_node_isPullback_map (η : k →+* K) (n : NodeLabel ι)
    (P : ((D.leftLine n.1.1).map η).UnitMinor) (Q : ((D.rightLine n.1.2).map η).UnitMinor)
    {X : Scheme} (i : X ⟶ polynomialP3 (.of K)) [Mono i]
    (a b : polynomialP1 (.of K) ⟶ X) (ha : a ≫ i = P.embedding) (hb : b ≫ i = Q.embedding) :
    ∃ (s t : Spec (.of K) ⟶ polynomialP1 (.of K)),
      IsPullback s t a b ∧ s ≫ a ≫ i ≫ projModelToSpec K 3 = 𝟙 _ := by
  let n' : NodeLabel (η.comp ι) := ⟨n.1, (edge_baseExtend η n.1.1 n.1.2).mpr n.2⟩
  have hA := D.baseExtend_left η n.1.1
  have hB := D.baseExtend_right η n.1.2
  exact (D.baseExtend η).exists_node_isPullback n' (hA.symm ▸ P) (hB.symm ▸ Q) i a b
    (ha.trans (LineFrame.UnitMinor.embedding_congr_frame hA.symm P).symm)
    (hb.trans (LineFrame.UnitMinor.embedding_congr_frame hB.symm Q).symm)

end Configuration
end HartshorneC

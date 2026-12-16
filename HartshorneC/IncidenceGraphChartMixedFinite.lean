module

public import HartshorneC.IncidenceGraphChartMixedPullback
public import HartshorneC.IncidenceGraphChartDoubleCoverBoundary
public import HartshorneC.IncidenceGraphChartFinite

/-! The Frobenius graph on the product of the source finite and target infinity charts. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open HartshorneC.IncidenceLegendre HartshorneC.OddGraph
open HartshorneC.DivisorLegendre (affineOpen infinityOpen overlapOpen resFunction)
open HartshorneC.DivisorConnection (doubleCoverU doubleCover_overlap)
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass (chartY_projectionOf)

namespace HartshorneC.IncidenceGraphChart

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option quotPrecheck false

variable {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (param : k)

local notation "q" => frobenius k p param
local notation "F" => relativeFrobenius p param
local notation "G" => relativeFrobeniusGraph p k param
local notation "S" => product param q
local notation "π₁" => pullback.fst (family param).map (family q).map
local notation "π₂" => pullback.snd (family param).map (family q).map

/-- The first graph projection is the identity. -/
theorem relativeFrobeniusGraph_fst : G ≫ π₁ = 𝟙 _ :=
  graph_fst _ _

/-- The second graph projection is relative Frobenius. -/
theorem relativeFrobeniusGraph_snd : G ≫ π₂ = F :=
  graph_snd _ _

theorem relativeFrobeniusGraph_preimage_le_fst {U : (S).Opens} {V : (family param).total.Opens}
    (h : U ≤ π₁ ⁻¹ᵁ V) : G ⁻¹ᵁ U ≤ V := by
  have H := (G).preimage_mono h
  rwa [← Scheme.Hom.comp_preimage, relativeFrobeniusGraph_fst] at H

theorem relativeFrobeniusGraph_preimage_le_snd {U : (S).Opens} {V : (family q).total.Opens}
    (h : U ≤ π₂ ⁻¹ᵁ V) : G ⁻¹ᵁ U ≤ F ⁻¹ᵁ V := by
  have H := (G).preimage_mono h
  rwa [← Scheme.Hom.comp_preimage, relativeFrobeniusGraph_snd] at H

theorem relativeFrobeniusGraph_app_fst {U : (S).Opens} {V : (family param).total.Opens}
    (h : U ≤ π₁ ⁻¹ᵁ V) (x : Γ((family param).total, V)) :
    (G).app U ((π₁).appLE V U h x) =
      resFunction (relativeFrobeniusGraph_preimage_le_fst p param h) x := by
  have H := appLE_app_of_comp G π₁ (𝟙 _) (relativeFrobeniusGraph_fst p param) h
    (relativeFrobeniusGraph_preimage_le_fst p param h)
  exact ConcreteCategory.congr_hom H x

theorem relativeFrobeniusGraph_app_snd {U : (S).Opens} {V : (family q).total.Opens}
    (h : U ≤ π₂ ⁻¹ᵁ V) (x : Γ((family q).total, V)) :
    (G).app U ((π₂).appLE V U h x) =
      (F).appLE V (G ⁻¹ᵁ U) (relativeFrobeniusGraph_preimage_le_snd p param h) x :=
  ConcreteCategory.congr_hom
    (appLE_app_of_comp G π₂ F (relativeFrobeniusGraph_snd p param) h
      (relativeFrobeniusGraph_preimage_le_snd p param h)) x

/-- The product of the finite chart of the source with the infinity chart of the target. -/
abbrev finiteInfinityProductOpen : (S).affineOpens :=
  targetInfinityProductOpen param q (affineChart param) (affineChart_projection param)

local notation "U" => (finiteInfinityProductOpen p param).val

/-- The finite horizontal coordinate of the first factor on the mixed product chart. -/
def finiteInfinityLeftX : Γ(S, U) :=
  (π₁).appLE (affineOpen param) U
    (productSpecOpen_le_fst_preimage _ _ _ _ (affineChart_projection param) (chartY_projectionOf (curve q)))
    (DivisorLegendre.affineX param)

/-- The reciprocal coordinate of the second factor on the mixed product chart. -/
def finiteInfinityRightU : Γ(S, U) :=
  targetInfinityPullRight param q (affineChart param) (affineChart_projection param) (doubleCoverU q)

/-- On the mixed chart the Frobenius graph satisfies `1 − x₁ᵖ u₂ = 0`. -/
theorem finiteInfinityProduct_graph_mem [IsSeparated (family q).map] :
    1 - finiteInfinityLeftX p param ^ p * finiteInfinityRightU p param ∈
      (G).ker.ideal (finiteInfinityProductOpen p param) := by
  haveI := isClosedImmersion_relativeFrobeniusGraph p k param
  let V := G ⁻¹ᵁ U
  have h₁ : U ≤ π₁ ⁻¹ᵁ affineOpen param :=
    productSpecOpen_le_fst_preimage _ _ _ _ (affineChart_projection param) (chartY_projectionOf (curve q))
  have h₂ : U ≤ π₂ ⁻¹ᵁ infinityOpen q :=
    productSpecOpen_le_snd_preimage _ _ _ _ (affineChart_projection param) (chartY_projectionOf (curve q))
  have hx : V ≤ affineOpen param := relativeFrobeniusGraph_preimage_le_fst p param h₁
  have hFu : V ≤ F ⁻¹ᵁ infinityOpen q := relativeFrobeniusGraph_preimage_le_snd p param h₂
  have hFx : V ≤ F ⁻¹ᵁ affineOpen q := (relativeFrobenius_preimage_affineOpen p param).symm ▸ hx
  have hFo : V ≤ F ⁻¹ᵁ overlapOpen q := by
    change V ≤ F ⁻¹ᵁ (affineOpen q ⊓ infinityOpen q)
    rw [Scheme.Hom.preimage_inf]
    exact le_inf hFx hFu
  have hxG : (G).app U (finiteInfinityLeftX p param) = resFunction hx (DivisorLegendre.affineX param) :=
    relativeFrobeniusGraph_app_fst p param h₁ _
  have huG : (G).app U (finiteInfinityRightU p param) = (F).appLE _ V hFu (doubleCoverU q) :=
    relativeFrobeniusGraph_app_snd p param h₂ _
  have h := congrArg ((F).appLE (overlapOpen q) V hFo).hom (doubleCover_overlap q).1
  simp only [map_mul, map_one] at h
  have hl : overlapOpen q ≤ affineOpen q := inf_le_left
  have hr : overlapOpen q ≤ infinityOpen q := inf_le_right
  have Hx := appLE_resFunction_target F hFo hl hFx (DivisorLegendre.affineX q)
  have Hu := appLE_resFunction_target F hFo hr hFu (doubleCoverU q)
  have h := (congrArg₂ (· * ·) Hu Hx).symm.trans h
  rw [relativeFrobenius_appLE_affineX p param hx hFx] at h
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
  change ((G).app U).hom _ = 0
  simp only [map_sub, map_one, map_mul, map_pow]
  change 1 - (G).app U (finiteInfinityLeftX p param) ^ p * (G).app U (finiteInfinityRightU p param) = 0
  rw [hxG, huG, mul_comm, h, sub_self]

#print axioms finiteInfinityProduct_graph_mem

end HartshorneC.IncidenceGraphChart

module

public import HartshorneC.IncidenceGraphChartSpec
public import HartshorneC.DivisorLegendreDifferentialCharts

/-! The tensor-product coordinate inclusions are restrictions of pullbacks of functions. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HartshorneC.DivisorLegendre (chartRingIso)
open scoped TensorProduct

namespace HartshorneC.IncidenceGraphChart

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {A C : Type u} [CommRing A] [CommRing C]
  {X Y : Scheme.{u}} (i : Spec (.of A) ⟶ X) (j : Spec (.of C) ⟶ Y)
  [IsOpenImmersion i] [IsOpenImmersion j]
  (π : Y ⟶ X) (f : CommRingCat.of A ⟶ CommRingCat.of C)
  (hcomp : j ≫ π = Spec.map f ≫ i)
  (h : j ''ᵁ ⊤ ≤ π ⁻¹ᵁ (i ''ᵁ ⊤))

include hcomp in
/-- The pullback of a section through a morphism with a given affine presentation. -/
theorem chartRingIso_appLE :
    (chartRingIso i).hom ≫ π.appLE (i ''ᵁ ⊤) (j ''ᵁ ⊤) h =
      f ≫ (chartRingIso j).hom := by
  apply (cancel_mono (j.appIso ⊤).hom).mp
  simp only [chartRingIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  have happ {g₁ g₂ : Spec (.of C) ⟶ X}
      (hg : g₁ = g₂) (h₁ : ⊤ ≤ g₁ ⁻¹ᵁ (i ''ᵁ ⊤)) (h₂ : ⊤ ≤ g₂ ⁻¹ᵁ (i ''ᵁ ⊤)) :
      g₁.appLE _ _ h₁ = g₂.appLE _ _ h₂ := by
    subst g₂
    rfl
  have heq : π.appLE _ _ h ≫ (j.appIso ⊤).hom = (i.appIso ⊤).hom ≫ (Spec.map f).appTop := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
    change (j ≫ π).appLE _ _ _ = i.appLE _ _ _ ≫ (Spec.map f).appLE ⊤ ⊤ (by rw [Scheme.Hom.preimage_top])
    rw [Scheme.Hom.appLE_comp_appLE]
    exact happ hcomp _ _
  rw [heq, Iso.inv_hom_id_assoc]
  exact (Scheme.ΓSpecIso_inv_naturality f).symm

section Product

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]
  {X Y : Scheme.{u}} (x : X ⟶ Spec (.of R)) (y : Y ⟶ Spec (.of R))
  (i : Spec (.of A) ⟶ X) (j : Spec (.of B) ⟶ Y)
  (hi : i ≫ x = Spec.map (algMap R A)) (hj : j ≫ y = Spec.map (algMap R B))
  [IsOpenImmersion i] [IsOpenImmersion j]

/-- The affine product is contained in the inverse image of the first factor chart. -/
theorem productSpecOpen_le_fst_preimage :
    (productSpecOpen x y i j hi hj).val ≤ pullback.fst x y ⁻¹ᵁ (i ''ᵁ ⊤) := by
  rw [productSpecOpen_eq_inf, Scheme.Hom.image_top_eq_opensRange]
  exact inf_le_left

/-- The affine product is contained in the inverse image of the second factor chart. -/
theorem productSpecOpen_le_snd_preimage :
    (productSpecOpen x y i j hi hj).val ≤ pullback.snd x y ⁻¹ᵁ (j ''ᵁ ⊤) := by
  rw [productSpecOpen_eq_inf, Scheme.Hom.image_top_eq_opensRange]
  exact inf_le_right

/-- The first tensor inclusion transports to pullback of functions from the first chart. -/
theorem productSpecRingIso_inv_leftMap :
    leftMap R A B ≫ (productSpecRingIso x y i j hi hj).inv =
      (chartRingIso i).hom ≫ (pullback.fst x y).appLE _ _
        (productSpecOpen_le_fst_preimage x y i j hi hj) :=
  (chartRingIso_appLE i (productSpecChart x y i j hi hj) (pullback.fst x y)
    (leftMap R A B) (productSpecChart_fst x y i j hi hj)
    (productSpecOpen_le_fst_preimage x y i j hi hj)).symm

/-- The second tensor inclusion transports to pullback of functions from the second chart. -/
theorem productSpecRingIso_inv_rightMap :
    rightMap R A B ≫ (productSpecRingIso x y i j hi hj).inv =
      (chartRingIso j).hom ≫ (pullback.snd x y).appLE _ _
        (productSpecOpen_le_snd_preimage x y i j hi hj) :=
  (chartRingIso_appLE j (productSpecChart x y i j hi hj) (pullback.snd x y)
    (rightMap R A B) (productSpecChart_snd x y i j hi hj)
    (productSpecOpen_le_snd_preimage x y i j hi hj)).symm

#print axioms productSpecRingIso_inv_leftMap
#print axioms productSpecRingIso_inv_rightMap

end Product

end HartshorneC.IncidenceGraphChart

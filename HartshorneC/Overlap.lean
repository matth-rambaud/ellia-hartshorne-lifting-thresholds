module

public import HartshorneC.NodeDetection

/-! The overlap argument via a single cokernel. Local branch data and
primitives of the overlap cocycle glue in this cokernel. Its defining
short exact sequence supplies the lift required by the node argument. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace HartshorneC.TwoExtension

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]
    {L Z J O : C} (E : TwoExtension L Z) (j : E.B ⟶ J)

def overlapMap : E.B ⟶ J ⊞ E.D := biprod.lift j (E.g ≫ E.h)

instance [Mono j] : Mono (E.overlapMap j) :=
  mono_of_mono_fac (biprod.lift_fst j (E.g ≫ E.h))

def projection : cokernel (E.overlapMap j) ⟶ Z :=
  cokernel.desc _ (biprod.snd ≫ E.k) (by
    simp only [overlapMap, biprod.lift_snd_assoc, Category.assoc, E.hk, comp_zero])

@[reassoc (attr := simp)]
theorem projection_eq :
    cokernel.π (E.overlapMap j) ≫ E.projection j = biprod.snd ≫ E.k :=
  cokernel.π_desc _ _ _

theorem overlap_shortExact [Mono j] :
    (ShortComplex.mk _ _ (cokernel.condition (E.overlapMap j))).ShortExact :=
  { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }

variable [HasExt.{w} C]

/-- The projection kills the two-step boundary. -/
theorem boundary_zero_of_projection [Mono j] (v : O ⟶ cokernel (E.overlapMap j)) :
    E.boundary (v ≫ E.projection j) = 0 := by
  let S := ShortComplex.mk _ _ (cokernel.condition (E.overlapMap j))
  let a : S ⟶ ShortComplex.mk E.h E.k E.hk :=
    ShortComplex.homMk E.g biprod.snd (E.projection j)
      (biprod.lift_snd _ _).symm (E.projection_eq j).symm
  have hn : (E.overlap_shortExact j).extClass.comp (Ext.mk₀ E.g) (add_zero 1) =
      (Ext.mk₀ (E.projection j)).comp E.first (zero_add 1) :=
    (E.overlap_shortExact j).extClass_naturality E.right a
  apply E.boundary_zero_of_lift ((Ext.mk₀ v).comp (E.overlap_shortExact j).extClass (zero_add 1))
  rw [Ext.comp_assoc_of_third_deg_zero, hn,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

end HartshorneC.TwoExtension

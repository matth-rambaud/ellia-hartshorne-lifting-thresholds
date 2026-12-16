module

public import HartshorneC.DivisorConnectionPrincipalPartReading
public import HartshorneC.DivisorConnectionInfinityChart

/-! Read reciprocal chart coordinates after pullback from a factor of the product. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass

namespace HartshorneC.DivisorConnection

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option quotPrecheck false

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [IsIntegral X]
  (f : X ⟶ Spec (.of k)) (g : X ⟶ Y)

/-- Pulling a function to two different chart opens reads the same rational
function in the function field. -/
theorem generic_pullback_function_eq {U : Y.Opens} {C D : X.Opens}
    (hC : C ≤ g ⁻¹ᵁ U) (hD : D ≤ g ⁻¹ᵁ U) (hneC : Nonempty C) (hneD : Nonempty D)
    (hneCD : Nonempty ↥(C ⊓ D)) (a : Γ(Y, U)) :
    chartGenericAlgHom f C hneC ((g.appLE U C hC).hom a) =
      chartGenericAlgHom f D hneD ((g.appLE U D hD).hom a) := by
  let i := chartGenericAlgHom f (C ⊓ D) hneCD
  have hl := ConcreteCategory.congr_hom (g.appLE_map hC (homOfLE (inf_le_left : C ⊓ D ≤ C)).op) a
  have hr := ConcreteCategory.congr_hom (g.appLE_map hD (homOfLE (inf_le_right : C ⊓ D ≤ D)).op) a
  change restrictFunction (inf_le_left : C ⊓ D ≤ C) ((g.appLE U C hC).hom a) = _ at hl
  change restrictFunction (inf_le_right : C ⊓ D ≤ D) ((g.appLE U D hD).hom a) = _ at hr
  have he := congrArg i (hl.trans hr.symm)
  change chartGenericAlgHom f (C ⊓ D) hneCD _ = chartGenericAlgHom f (C ⊓ D) hneCD _ at he
  rwa [chartGenericAlgHom_restrict f inf_le_left hneC hneCD,
    chartGenericAlgHom_restrict f inf_le_right hneD hneCD] at he

/-- The two reciprocal-coordinate relations continue to hold for the
rational values of the pullback coordinates on any two chart opens. -/
theorem generic_pullback_coordinates_at_infinity
    {U V : Y.Opens} {C D : X.Opens} (hC : C ≤ g ⁻¹ᵁ U) (hD : D ≤ g ⁻¹ᵁ V)
    (hneC : Nonempty C) (hneD : Nonempty D) (hneCD : Nonempty ↥(C ⊓ D))
    (x y : Γ(Y, U)) (u v : Γ(Y, V))
    (hu : restrictFunction (inf_le_right : U ⊓ V ≤ V) u *
      restrictFunction (inf_le_left : U ⊓ V ≤ U) x = 1)
    (hv : restrictFunction (inf_le_right : U ⊓ V ≤ V) v *
      restrictFunction (inf_le_left : U ⊓ V ≤ U) x ^ 2 =
        restrictFunction (inf_le_left : U ⊓ V ≤ U) y) :
    let i := chartGenericAlgHom f C hneC
    let j := chartGenericAlgHom f D hneD
    j ((g.appLE V D hD).hom u) = (i ((g.appLE U C hC).hom x))⁻¹ ∧
      j ((g.appLE V D hD).hom v) = i ((g.appLE U C hC).hom y) / (i ((g.appLE U C hC).hom x)) ^ 2 := by
  let E := C ⊓ D
  let hE : E ≤ g ⁻¹ᵁ (U ⊓ V) := by
    rw [g.preimage_inf]
    exact inf_le_inf hC hD
  let phi := (g.appLE (U ⊓ V) E hE).hom
  have hleft (a : Γ(Y, U)) : restrictFunction (inf_le_left : E ≤ C) ((g.appLE U C hC).hom a) =
      phi (restrictFunction (inf_le_left : U ⊓ V ≤ U) a) := by
    have hl := g.appLE_map hC (homOfLE (inf_le_left : E ≤ C)).op
    have hr := g.map_appLE hE (homOfLE (inf_le_left : U ⊓ V ≤ U)).op
    exact ConcreteCategory.congr_hom (hl.trans hr.symm) a
  have hright (a : Γ(Y, V)) : restrictFunction (inf_le_right : E ≤ D) ((g.appLE V D hD).hom a) =
      phi (restrictFunction (inf_le_right : U ⊓ V ≤ V) a) := by
    have hl := g.appLE_map hD (homOfLE (inf_le_right : E ≤ D)).op
    have hr := g.map_appLE hE (homOfLE (inf_le_right : U ⊓ V ≤ V)).op
    exact ConcreteCategory.congr_hom (hl.trans hr.symm) a
  apply generic_coordinates_at_infinity f hneC hneD hneCD
  · rw [hright, hleft, ← map_mul, hu, map_one]
  · rw [hright, hleft, hleft, ← map_pow, ← map_mul, hv]

/-- The generic values of the two double-cover functions are `1/x` and
`y/x²` after pulling back from a Legendre curve. -/
theorem generic_pullback_legendre_coordinates (param : k) (g : X ⟶ projOf (IncidenceLegendre.curve param))
    {C D : X.Opens} (hC : C ≤ g ⁻¹ᵁ DivisorLegendre.affineOpen param)
    (hD : D ≤ g ⁻¹ᵁ DivisorLegendre.infinityOpen param)
    (hneC : Nonempty C) (hneD : Nonempty D) (hneCD : Nonempty ↥(C ⊓ D)) :
    let i := chartGenericAlgHom f C hneC
    let j := chartGenericAlgHom f D hneD
    let phi := (g.appLE _ _ hC).hom
    let psi := (g.appLE _ _ hD).hom
    j (psi (doubleCoverU param)) = (i (phi (DivisorLegendre.affineX param)))⁻¹ ∧
      j (psi (doubleCoverV param)) =
        i (phi (DivisorLegendre.affineY param)) / (i (phi (DivisorLegendre.affineX param))) ^ 2 :=
  generic_pullback_coordinates_at_infinity f g hC hD hneC hneD hneCD
    (DivisorLegendre.affineX param) (DivisorLegendre.affineY param) (doubleCoverU param)
    (doubleCoverV param) (doubleCover_overlap param).1 (doubleCover_overlap param).2

#print axioms generic_pullback_coordinates_at_infinity
#print axioms generic_pullback_legendre_coordinates
#print axioms generic_pullback_function_eq

end HartshorneC.DivisorConnection

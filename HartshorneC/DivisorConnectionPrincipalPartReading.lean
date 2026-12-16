module

public import HartshorneC.DivisorConnectionChartReading
public import HartshorneC.DivisorConnectionPrincipalPart

/-! Read the source correction as a regular function on a chart at infinity. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Polynomial TopologicalSpace
open scoped Polynomial

namespace HartshorneC.DivisorConnection

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y] (f : Y ⟶ Spec (.of k))

local notation "K" => Y.functionField

/-- Reading a polynomial in a chart coordinate in the function field
is evaluation of the same polynomial at the rational coordinate. -/
theorem chartGenericAlgHom_eval (U : Y.Opens) (hne : Nonempty U) (P : k[X]) (a : Γ(Y, U)) :
    letI := chartAlgebra f U
    letI := genericSpecAlgebra f
    chartGenericAlgHom f U hne ((P.map (algebraMap k Γ(Y, U))).eval a) =
      P.eval₂ (algebraMap k K) (chartGenericAlgHom f U hne a) := by
  let := chartAlgebra f U
  let := genericSpecAlgebra f
  let phi := chartGenericAlgHom f U hne
  rw [eval_map]
  change phi.toRingHom _ = _
  rw [hom_eval₂]
  congr 1
  ext r
  exact phi.commutes r

/-- The reciprocal-coordinate relations, expressed on the overlap, give the
same relations in the common function field. -/
theorem generic_coordinates_at_infinity {U V : Y.Opens}
    (hne : Nonempty U) (hneV : Nonempty V) (hn : Nonempty ↥(U ⊓ V))
    (x y : Γ(Y, U)) (u v : Γ(Y, V))
    (hu : restrictFunction (inf_le_right : U ⊓ V ≤ V) u *
      restrictFunction (inf_le_left : U ⊓ V ≤ U) x = 1)
    (hv : restrictFunction (inf_le_right : U ⊓ V ≤ V) v *
      restrictFunction (inf_le_left : U ⊓ V ≤ U) x ^ 2 =
        restrictFunction (inf_le_left : U ⊓ V ≤ U) y) :
    chartGenericAlgHom f V hneV u = (chartGenericAlgHom f U hne x)⁻¹ ∧
      chartGenericAlgHom f V hneV v = chartGenericAlgHom f U hne y / (chartGenericAlgHom f U hne x) ^ 2 := by
  let phi := chartGenericAlgHom f (U ⊓ V) hn
  have hu' := congrArg phi hu
  have hv' := congrArg phi hv
  simp only [map_mul, map_one, map_pow, phi, chartGenericAlgHom_restrict f inf_le_left hne hn,
    chartGenericAlgHom_restrict f inf_le_right hneV hn] at hu' hv'
  have hx : chartGenericAlgHom f U hne x ≠ 0 := by
    intro hx
    rw [hx, mul_zero] at hu'
    exact zero_ne_one hu'
  exact ⟨eq_inv_of_mul_eq_one_left hu', (eq_div_iff (pow_ne_zero _ hx)).2 hv'⟩

/-- The remainder after the polynomial correction is represented by a
regular function on the source infinity chart. The input coordinates need
only have the stated identities on the intersection of the two charts. -/
theorem source_infinity_correction (p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2) (param : k)
    (hasse : (OddLegendre.cubic param ^ ((p - 1) / 2)).coeff (p - 1) = 0)
    {U V : Y.Opens} (hne : Nonempty U) (hneV : Nonempty V) (hn : Nonempty ↥(U ⊓ V))
    (x y : Γ(Y, U)) (u v : Γ(Y, V))
    (hu : restrictFunction (inf_le_right : U ⊓ V ≤ V) u *
      restrictFunction (inf_le_left : U ⊓ V ≤ U) x = 1)
    (hv : restrictFunction (inf_le_right : U ⊓ V ≤ V) v *
      restrictFunction (inf_le_left : U ⊓ V ≤ U) x ^ 2 =
        restrictFunction (inf_le_left : U ⊓ V ≤ U) y)
    (hxy : letI := chartAlgebra f U
      y ^ 2 = ((OddLegendre.cubic param).map (algebraMap k Γ(Y, U))).eval x) :
    letI := chartAlgebra f U
    letI := chartAlgebra f V
    let i := chartGenericAlgHom f U hne
    let j := chartGenericAlgHom f V hneV
    j (v * ((infinityRemainder param p).map (algebraMap k Γ(Y, V))).eval u) =
      (i y) ^ p / (i x) ^ p - i (y * ((correction param p).map (algebraMap k Γ(Y, U))).eval x) := by
  let := chartAlgebra f U
  let := chartAlgebra f V
  let := genericSpecAlgebra f
  let i := chartGenericAlgHom f U hne
  let j := chartGenericAlgHom f V hneV
  obtain ⟨hu', hv'⟩ := generic_coordinates_at_infinity f hne hneV hn x y u v hu hv
  have hx : i x ≠ 0 := by
    have he := congrArg (chartGenericAlgHom f (U ⊓ V) hn) hu
    rw [map_mul, map_one, chartGenericAlgHom_restrict f inf_le_right hneV hn,
      chartGenericAlgHom_restrict f inf_le_left hne hn] at he
    intro hx
    change chartGenericAlgHom f U hne x = 0 at hx
    rw [hx, mul_zero] at he
    exact zero_ne_one he
  have hy : (i y) ^ 2 = (OddLegendre.cubic param).eval₂ (algebraMap k K) (i x) := by
    have he := congrArg i hxy
    rw [map_pow] at he
    exact he.trans (chartGenericAlgHom_eval f U hne (OddLegendre.cubic param) x)
  change j (v * ((infinityRemainder param p).map (algebraMap k Γ(Y, V))).eval u) =
    (i y) ^ p / (i x) ^ p - i (y * ((correction param p).map (algebraMap k Γ(Y, U))).eval x)
  rw [map_mul, map_mul, chartGenericAlgHom_eval, chartGenericAlgHom_eval]
  change _ = _
  rw [show j u = (i x)⁻¹ from hu', show j v = i y / (i x) ^ 2 from hv']
  exact (legendre_principal_part (algebraMap k K) param p hp hp₂ hasse (i x) (i y) hx hy).symm

#print axioms generic_coordinates_at_infinity
#print axioms source_infinity_correction

end HartshorneC.DivisorConnection

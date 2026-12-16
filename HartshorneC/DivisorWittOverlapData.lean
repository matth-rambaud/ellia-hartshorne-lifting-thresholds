module

public import HartshorneC.DivisorWittLocal
public import Mathlib.Algebra.Category.Ring.Basic

/-! Data on one actual lifted overlap. The divided differences are supplied
by the embedding discrepancy and have the same reductions as the divided
differences constructed by the local arithmetic. -/

@[expose] public noncomputable section

open CategoryTheory

namespace HartshorneC.WittCurve

universe u

/-- The arithmetic data of two parameter charts on a first Witt overlap.
The last hypothesis identifies the given divided coordinate differences
with the actual differences of the two section lifts. -/
structure OverlapData (R : Type u) [CommRing R] (jac Az AZ : R) where
  liftRing : CommRingCat.{u}
  reduce : liftRing →+* R
  exactReduction : ExactReductionByTwo reduce
  lam : liftRing
  z : liftRing
  Z : liftRing
  c : liftRing
  d : liftRing
  e : liftRing
  u : liftRing
  a : Fin 4 → liftRing
  b : Fin 4 → liftRing
  ap : Fin 4 → liftRing
  bp : Fin 4 → liftRing
  divided : Fin 4 → liftRing
  f : Fin 4 → R
  g : Fin 4 → R
  D : R →+ R
  DZ : R →+ R
  leibniz : ∀ x y : R, D (x * y) = D x * y + x * D y
  lamInv : R
  jacInv : R
  ρ : R
  ρZ : R
  hZ : R
  parameter_normalized : D (reduce z) = 1
  frame_inverse : reduce lam * lamInv = 1
  jacobian_eq : D (reduce Z) = jac
  jacobian_inverse : jac * jacInv = 1
  derivative_change : ∀ r : R, DZ r = jacInv * D r
  frame_decomposition : reduce lam = reduce c ^ 2 + reduce z * reduce d ^ 2
  frame_parameter_decomposition : reduce lam * reduce Z = reduce e ^ 2 + reduce z * reduce u ^ 2
  left_decomposition : ∀ i, f i = reduce (a i) ^ 2 + reduce z * reduce (b i) ^ 2
  right_decomposition : ∀ i,
    scaleRow lamInv f i = reduce (ap i) ^ 2 + reduce Z * reduce (bp i) ^ 2
  euler_annihilator : dot f g = 0
  tangent_annihilator : dot (dRow D f) g = 0
  left_minors : ComplementaryMinors f (dRow D f) g (dRow D g) ρ
  right_minors : ComplementaryMinors (scaleRow lamInv f) (dRow DZ (scaleRow lamInv f))
    (scaleRow (reduce lam * jacInv) g) (dRow DZ (scaleRow (reduce lam * jacInv) g)) ρZ
  left_primitive : quadratic f g ρ = Az ^ 2 + reduce z * rootContraction g (reduce ∘ a) (reduce ∘ b) ^ 2
  right_primitive : quadratic (scaleRow lamInv f) (scaleRow (reduce lam * jacInv) g) ρZ =
    AZ ^ 2 + reduce Z * hZ ^ 2
  i : Fin 4
  j : Fin 4
  pivot_distinct : i ≠ j
  unit_pivot : IsUnit (minor f (dRow D f) i j)
  actual_difference : ∀ i,
    ((a i) ^ 2 + z * (b i) ^ 2) - lam * ((ap i) ^ 2 + Z * (bp i) ^ 2) = 2 * divided i

variable {R : Type u} [CommRing R] {jac Az AZ : R}

/-- In the first local frame the contraction of the given divided
coordinate discrepancies is the difference of the two primitives. -/
theorem OverlapData.contraction_eq_primitive [CharP R 2] [IsReduced R]
    (W : OverlapData R jac Az AZ) : dot W.g (W.reduce ∘ W.divided) = Az + jac * AZ := by
  obtain ⟨δ, hδ, ht⟩ := overlap_pairing_from_local_primitives W.exactReduction
    W.D W.DZ W.leibniz W.lam W.z W.Z W.c W.d W.e W.u W.a W.b W.ap W.bp W.f W.g
    W.lamInv W.jacInv W.ρ W.ρZ Az AZ W.hZ W.parameter_normalized W.frame_inverse
    (W.jacobian_eq.symm ▸ W.jacobian_inverse) W.derivative_change W.frame_decomposition
    W.frame_parameter_decomposition W.left_decomposition W.right_decomposition W.euler_annihilator
    W.tangent_annihilator W.left_minors W.right_minors W.left_primitive W.right_primitive
    W.i W.j W.pivot_distinct W.unit_pivot
  have h : W.reduce ∘ W.divided = W.reduce ∘ δ := by
    funext i
    exact (W.exactReduction.double_eq_iff _ _).mp ((W.actual_difference i).symm.trans (hδ i))
  rw [h, ht, W.jacobian_eq]

#print axioms OverlapData.contraction_eq_primitive

end HartshorneC.WittCurve

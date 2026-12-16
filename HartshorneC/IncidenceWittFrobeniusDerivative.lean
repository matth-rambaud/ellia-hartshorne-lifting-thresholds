module

public import HartshorneC.IncidenceWittFrobenius
public import StacksFrontier.RingTheory.Smooth.Reduced

/-! Derivative and primitive formulas for the square decomposition. -/

@[expose] public noncomputable section

namespace HartshorneC.WittCurve

universe u

variable {R : Type u} [CommRing R] [CharP R 2]

/-- A normalized derivative on a ring with square decompositions is square
zero and its constants are squares. -/
theorem derivative_properties_of_square_decompositions (D : R →+ R)
    (leibniz : ∀ x y, D (x * y) = D x * y + x * D y) (z : R) (hz : D z = 1)
    (hdecomp : ∀ r : R, ∃ a b : R, r = a ^ 2 + z * b ^ 2) :
    (∀ r, D (D r) = 0) ∧ (∀ r, D r = 0 → ∃ a, r = a ^ 2) := by
  have hderiv (r : R) : ∃ a b, r = a ^ 2 + z * b ^ 2 ∧ D r = b ^ 2 := by
    obtain ⟨a, b, hr⟩ := hdecomp r
    exact ⟨a, b, hr, by rw [hr, derivative_of_square_decomposition D leibniz z a b hz]⟩
  refine ⟨?_, ?_⟩
  · intro r
    obtain ⟨_, b, _, hb⟩ := hderiv r
    rw [hb, map_sq_of_charTwo D leibniz]
  · intro r hr
    obtain ⟨a, _, he, hb⟩ := hderiv r
    exact ⟨a, by rwa [← hb, hr, mul_zero, add_zero] at he⟩

variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2]
  [Algebra (Polynomial k) R] [Algebra.Etale (Polynomial k) R]

/-- Étale parameter rings admit unique pairs of regular square roots even
if the ring has several components. -/
theorem existsUnique_square_decomposition_of_etale [Algebra k R]
    [IsScalarTower k (Polynomial k) R] (r : R) :
    ∃! ab : R × R, r = ab.1 ^ 2 + algebraMap (Polynomial k) R Polynomial.X * ab.2 ^ 2 := by
  let : IsReduced R := Algebra.isReduced_of_smooth (Polynomial k) R
  let D := (etaleParameterDerivative k R).toLinearMap.toAddMonoidHom
  let z := algebraMap (Polynomial k) R Polynomial.X
  obtain ⟨a, b, hr⟩ := square_decomposition_of_etale (k := k) r
  refine ⟨(a, b), hr, ?_⟩
  rintro ⟨a', b'⟩ hab
  obtain ⟨ha, hb⟩ := square_decomposition_unique D (etaleParameterDerivative_leibniz k R)
    z a' b' a b (etaleParameterDerivative_parameter k R) (hab.symm.trans hr)
  exact Prod.ext ha hb

/-- An étale parameter and a normalized derivative provide a regular
quadratic primitive under the annihilator and unit-minor conditions. -/
theorem exists_local_primitive_of_etale_square_decomposition
    (D : R →+ R) (leibniz : ∀ x y, D (x * y) = D x * y + x * D y)
    (hz : D (algebraMap (Polynomial k) R Polynomial.X) = 1)
    (f g : Fin 4 → R) (hfg : dot f g = 0) (hdfg : dot (dRow D f) g = 0)
    (i j : Fin 4) (hij : i ≠ j) (hu : IsUnit (minor f (dRow D f) i j)) :
    let z := algebraMap (Polynomial k) R Polynomial.X
    ∃ (a b : Fin 4 → R) (ρ Az : R),
      (∀ i, f i = a i ^ 2 + z * b i ^ 2) ∧
      ComplementaryMinors f (dRow D f) g (dRow D g) ρ ∧
      quadratic f g ρ = Az ^ 2 + z * rootContraction g a b ^ 2 := by
  let : IsReduced R := Algebra.isReduced_of_smooth (Polynomial k) R
  let z := algebraMap (Polynomial k) R Polynomial.X
  have hdecomp := square_decomposition_of_etale (k := k) (R := R)
  obtain ⟨hsquareZero, hclosed⟩ := derivative_properties_of_square_decompositions D leibniz
    z hz hdecomp
  choose a b hf using fun i => hdecomp (f i)
  obtain ⟨ρ, Az, hc, hq⟩ := exists_local_quadratic_primitive D leibniz hsquareZero
    hclosed z f g a b hz hf hfg hdfg i j hij hu
  exact ⟨a, b, ρ, Az, hf, hc, hq⟩

#print axioms derivative_properties_of_square_decompositions
#print axioms existsUnique_square_decomposition_of_etale
#print axioms exists_local_primitive_of_etale_square_decomposition

end HartshorneC.WittCurve

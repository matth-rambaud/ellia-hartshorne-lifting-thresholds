module

public import HartshorneC.DivisorConnectionChartForms
public import HartshorneC.DivisorConnectionChartReading
public import HartshorneC.DivisorConnectionGraphBundle

/-! Read the finite chart cancellation as an actual regular form on each selected basic open. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Polynomial TopologicalSpace
open AlgebraicGeometry.Scheme.Hom HartshorneC.IncidenceGraphFrame
open scoped Polynomial KaehlerDifferential

namespace HartshorneC.DivisorConnection

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type u} [Field k] {Y : Scheme.{u}} [IsIntegral Y] (f : Y ⟶ Spec (.of k))

local notation "Ω" => relativeDifferentials f
local notation "K" => Y.functionField

/-- The cubic over the ring of a chart when its coefficients are in the ground field. -/
abbrev chartPolynomial (U : Y.Opens) (G : k[X]) : Γ(Y, U)[X] :=
  letI := chartAlgebra f U
  G.map (algebraMap k Γ(Y, U))

private theorem chartPolynomial_map {V U : Y.Opens} (h : V ≤ U) (G : k[X]) :
    (chartPolynomial f U G).map (Y.presheaf.map (homOfLE h).op).hom = chartPolynomial f V G := by
  let := chartAlgebra f U
  let := chartAlgebra f V
  change (G.map (algebraMap k Γ(Y, U))).map (Y.presheaf.map (homOfLE h).op).hom =
    G.map (algebraMap k Γ(Y, V))
  rw [Polynomial.map_map]
  congr 1
  ext a
  exact restrict_chartAlgebraMap f h a

private theorem map_secant {A B : Type*} [CommRing A] [CommRing B] (phi : A →+* B)
    (G : A[X]) (a : A) : (secant G a).map phi = secant (G.map phi) (phi a) := by
  rw [secant, secant, map_divByMonic phi (monic_X_sub_C a), Polynomial.map_sub, map_X, map_C]

private theorem restrict_chartTest (G : k[X]) (c : GraphEquationChart) {U V : Y.Opens} (h : V ≤ U)
    (z a w b : Γ(Y, U)) : restrictFunction h (c.test (chartPolynomial f U G) z a w b) =
      c.test (chartPolynomial f V G) (restrictFunction h z) (restrictFunction h a)
        (restrictFunction h w) (restrictFunction h b) := by
  let phi := (Y.presheaf.map (homOfLE h).op).hom
  cases c <;> simp only [GraphEquationChart.test, map_sub, map_add]
  change phi ((secant (chartPolynomial f U G) a).eval z) =
    (secant (chartPolynomial f V G) (phi a)).eval (phi z)
  rw [← eval_map_apply phi, map_secant, chartPolynomial_map f h]

/-- For a finite double-cover product chart with boundary absent, the
explicit rational coefficient gives a regular connection form on the
basic open selected by a graph test. -/
theorem finiteChart_exists_form_on_basicOpen (p : ℕ) [CharP k p] (U : Y.affineOpens)
    (D B : Y.IdealSheafData) (G : k[X]) (z x w y c : Γ(Y, U.val))
    (omega : (Ω).val.obj (op U.val)) (hne : Nonempty U.val)
    (hD : D.ideal U = Ideal.span {z - x ^ p, w - y ^ p}) (hB : B.ideal U = ⊤)
    (hw : w ^ 2 = (chartPolynomial f U.val G).eval z)
    (hy : (y ^ p) ^ 2 = (chartPolynomial f U.val G).eval (x ^ p))
    (hz : z - x ^ p ≠ 0) (hwy : w - y ^ p ≠ 0) (hw₀ : w ≠ 0) (hp₂ : (2 : k) ≠ 0)
    (hω : letI := genericSpecAlgebra f
      KaehlerDifferential.D k K (chartGenericAlgHom f U.val hne z) =
        (2 * chartGenericAlgHom f U.val hne w) • genericForm f U.val hne omega)
    (j : GraphEquationChart)
    (hneV : Nonempty ↥(Y.basicOpen (j.test (chartPolynomial f U.val G) z (x ^ p) w (y ^ p)))) :
    letI := genericSpecAlgebra f
    let V := Y.affineBasicOpen (j.test (chartPolynomial f U.val G) z (x ^ p) w (y ^ p))
    let i := chartGenericAlgHom f U.val hne
    let alpha := ((i w + i (y ^ p)) / (i z - i (x ^ p)) + i c) • genericForm f U.val hne omega
    ∃ (a : LocalEquation D V) (b : LocalEquation B V) (beta : (Ω).val.obj (op V.val)),
      genericForm f V.val hneV beta = alpha - rationalDlog (KaehlerDifferential.D k K)
        (equationInFunctionField a hneV / equationInFunctionField b hneV) := by
  let := genericSpecAlgebra f
  let : CharP K p := charP_of_injective_algebraMap' k p
  let t := j.test (chartPolynomial f U.val G) z (x ^ p) w (y ^ p)
  let V := Y.affineBasicOpen t
  let h : V.val ≤ U.val := Y.basicOpen_le t
  let := chartAlgebra f V.val
  let psi := chartGenericAlgHom f V.val hneV
  let phi := (Y.presheaf.map (homOfLE h).op).hom
  let d := KaehlerDifferential.D k K
  let a := graphEquationOnBasicOpen U D (chartPolynomial f U.val G) z (x ^ p) w (y ^ p) j
    hD hw hy hz hwy hneV
  let b : LocalEquation B V := ⟨1, Submonoid.one_mem _, by
    change B.ideal V = Ideal.span {1}
    rw [← B.map_ideal_basicOpen U t, hB, Ideal.map_top, Ideal.span_singleton_one]⟩
  have hres (a : Γ(Y, U.val)) : psi (phi a) = chartGenericAlgHom f U.val hne a :=
    chartGenericAlgHom_restrict f h hne hneV a
  have hnφ : Function.Injective phi := @map_injective_of_isIntegral Y _ V.val U.val (homOfLE h) hneV
  have hnψ : Function.Injective psi := @Scheme.germToFunctionField_injective Y _ V.val hneV
  have hw' : (phi w) ^ 2 = (G.map (algebraMap k Γ(Y, V.val))).eval (phi z) := by
    change (phi w) ^ 2 = (chartPolynomial f V.val G).eval (phi z)
    rw [← chartPolynomial_map f h G, eval_map_apply, ← hw, map_pow]
  have hy' : ((phi y) ^ p) ^ 2 = (G.map (algebraMap k Γ(Y, V.val))).eval ((phi x) ^ p) := by
    change ((phi y) ^ p) ^ 2 = (chartPolynomial f V.val G).eval ((phi x) ^ p)
    rw [← map_pow phi x p, ← chartPolynomial_map f h G, eval_map_apply, ← hy, map_pow, map_pow]
  have hu : IsUnit (j.test (G.map (algebraMap k Γ(Y, V.val))) (phi z) ((phi x) ^ p) (phi w) ((phi y) ^ p)) := by
    have ht := Y.toRingedSpace.isUnit_res_basicOpen t
    change IsUnit (restrictFunction h t) at ht
    rw [restrict_chartTest f G j h z (x ^ p) w (y ^ p)] at ht
    change IsUnit (j.test (chartPolynomial f V.val G) (phi z) (phi (x ^ p)) (phi w) (phi (y ^ p))) at ht
    simpa only [map_pow] using ht
  have hz' : psi (phi z) ≠ psi ((phi x) ^ p) := by
    rw [← map_pow phi]
    exact fun h => hz (sub_eq_zero.mpr (hnφ (hnψ h)))
  have hwy' : psi (phi w) ≠ psi ((phi y) ^ p) := by
    rw [← map_pow phi]
    exact fun h => hwy (sub_eq_zero.mpr (hnφ (hnψ h)))
  have h2w' : 2 * psi (phi w) ≠ 0 := by
    apply mul_ne_zero
    · simpa only [map_ofNat, map_zero] using (algebraMap k K).injective.ne hp₂
    · simpa only [Function.comp_def, map_zero] using (hnψ.comp hnφ).ne hw₀
  let omegaV := restrictSection Ω h omega
  have hω' : d (psi (phi z)) = (2 * psi (phi w)) • genericForm f V.val hneV omegaV := by
    rw [hres z, hres w]
    rw [show omegaV = restrictSection Ω h omega by rfl, genericForm_restrict f h hne hneV]
    exact hω
  obtain ⟨r, hr⟩ := finiteChart_logarithmic_cancellation psi d p G (phi z) (phi x) (phi w) (phi y)
    (phi c) (genericForm f V.val hneV omegaV) j hw' hy' hu hz' hwy' h2w' hω'
  obtain ⟨beta, hbeta⟩ := exists_form_of_regular_coefficient f V.val hneV omegaV r
  refine ⟨a, b, beta, ?_⟩
  rw [hbeta, hr]
  have hnum : equationInFunctionField a hneV =
      psi (j.equation (phi z) ((phi x) ^ p) (phi w) ((phi y) ^ p)) := by
    change psi (phi (j.equation z (x ^ p) w (y ^ p))) = _
    cases j <;> simp only [GraphEquationChart.equation, map_one, map_sub, map_pow]
  have hden : equationInFunctionField b hneV = 1 := by
    change psi 1 = 1
    exact map_one psi
  rw [hnum, hden, div_one, ← map_pow phi, ← map_pow phi, hres z, hres w, hres (x ^ p), hres (y ^ p), hres c,
    show omegaV = restrictSection Ω h omega by rfl, genericForm_restrict f h hne hneV]

#print axioms finiteChart_exists_form_on_basicOpen

end HartshorneC.DivisorConnection

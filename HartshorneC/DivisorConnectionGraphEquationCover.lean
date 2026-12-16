module

public import HartshorneC.DivisorConnectionCharts
public import HartshorneC.IncidenceGraphFrameBasis
public import Mathlib.AlgebraicGeometry.FunctionField

/-!
# Basic opens for the finite Frobenius graph equations

A graph presented by two coordinate differences on an affine chart is
Cartier on four explicit basic opens. The smooth double-cover Jacobian
shows that the four basic opens cover the chart, including the branch
points. The equations here generate the actual restricted ideal sheaf.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Polynomial TopologicalSpace
open HartshorneC.IncidenceGraphFrame
open scoped Polynomial

namespace HartshorneC.DivisorConnection

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The opens where the graph is absent, where the first coordinate
generates its ideal, and where the second coordinate generates its ideal. -/
inductive GraphEquationChart where
  | offFirst
  | offSecond
  | nonbranch
  | branch

section Algebra

variable {A : Type*} [CommRing A]

/-- The function inverted on a graph chart. -/
def GraphEquationChart.test (c : GraphEquationChart) (G : A[X]) (z a w b : A) : A :=
  match c with
  | .offFirst => z - a
  | .offSecond => w - b
  | .nonbranch => w + b
  | .branch => (secant G a).eval z

/-- The local graph equation, before localizing at the chart function. -/
def GraphEquationChart.equation (c : GraphEquationChart) (z a w b : A) : A :=
  match c with
  | .offFirst | .offSecond => 1
  | .nonbranch => z - a
  | .branch => w - b

/-- The smoothness Jacobian implies that the four functions used to choose
a graph frame generate the unit ideal. -/
theorem graphEquationChart_span_eq_top (G : A[X]) (z a w b : A)
    (hJac : Ideal.span ({2 * w, G.derivative.eval z} : Set A) = ⊤) :
    Ideal.span (Set.range fun c : GraphEquationChart => c.test G z a w b) = ⊤ := by
  let I := Ideal.span (Set.range fun c : GraphEquationChart => c.test G z a w b)
  have h₁ : z - a ∈ I := Ideal.subset_span ⟨.offFirst, rfl⟩
  have h₂ : w - b ∈ I := Ideal.subset_span ⟨.offSecond, rfl⟩
  have h₃ : w + b ∈ I := Ideal.subset_span ⟨.nonbranch, rfl⟩
  have h₄ : (secant G a).eval z ∈ I := Ideal.subset_span ⟨.branch, rfl⟩
  have hw : 2 * w ∈ I := by
    rw [show 2 * w = (w - b) + (w + b) by ring]
    exact I.add_mem h₂ h₃
  have hd : G.derivative.eval z ∈ I := by
    have hprod := I.mul_mem_left ((secant G a).derivative.eval z) h₁
    rw [mul_comm, ← derivative_sub_secant] at hprod
    have hadd := I.add_mem hprod h₄
    rw [sub_add_cancel] at hadd
    exact hadd
  have hle : Ideal.span ({2 * w, G.derivative.eval z} : Set A) ≤ I :=
    Ideal.span_le.mpr (Set.insert_subset_iff.mpr ⟨hw, Set.singleton_subset_iff.mpr hd⟩)
  rw [hJac] at hle
  exact top_unique hle

/-- Upon inverting the test function, the two differences generate exactly
the principal ideal indicated by the chart. -/
theorem graphEquationChart_span_eq_singleton {B : Type*} [CommRing B] (phi : A →+* B)
    (c : GraphEquationChart) (G : A[X]) (z a w b : A)
    (hw : w ^ 2 = G.eval z) (hb : b ^ 2 = G.eval a) (hc : IsUnit (phi (c.test G z a w b))) :
    Ideal.span ({phi (z - a), phi (w - b)} : Set B) = Ideal.span {phi (c.equation z a w b)} := by
  have rel := congrArg phi (graph_relation G z a w b hw hb)
  simp only [map_mul] at rel
  cases c with
  | offFirst =>
      rw [GraphEquationChart.equation, map_one, Ideal.span_singleton_one]
      change IsUnit (phi (z - a)) at hc
      apply Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) hc
  | offSecond =>
      rw [GraphEquationChart.equation, map_one, Ideal.span_singleton_one]
      change IsUnit (phi (w - b)) at hc
      apply Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) hc
  | nonbranch =>
      rw [GraphEquationChart.equation, Ideal.span_pair_eq_span_left_iff_dvd]
      obtain ⟨u, hu⟩ := hc
      change (u : B) = phi (w + b) at hu
      refine ⟨phi ((secant G a).eval z) * ↑u⁻¹, ?_⟩
      calc
        phi (w - b) = phi (w - b) * (↑u * ↑u⁻¹) := by rw [u.mul_inv, mul_one]
        _ = _ := by rw [← mul_assoc, hu, rel, mul_assoc]
  | branch =>
      rw [GraphEquationChart.equation, Ideal.span_pair_eq_span_right_iff_dvd]
      obtain ⟨u, hu⟩ := hc
      change (u : B) = phi ((secant G a).eval z) at hu
      refine ⟨phi (w + b) * ↑u⁻¹, ?_⟩
      calc
        phi (z - a) = phi (z - a) * (↑u * ↑u⁻¹) := by rw [u.mul_inv, mul_one]
        _ = _ := by rw [← mul_assoc, hu, ← rel, mul_assoc]

end Algebra

section Scheme

variable {X : Scheme.{u}} (U : X.affineOpens)

/-- Every point of the affine chart belongs to a basic open with one of the
four graph equations. -/
theorem exists_graphEquationChart_mem (G : Γ(X, U.val)[X]) (z a w b : Γ(X, U.val))
    (hJac : Ideal.span ({2 * w, G.derivative.eval z} : Set Γ(X, U.val)) = ⊤)
    (x : X) (hx : x ∈ U.val) : ∃ c : GraphEquationChart, x ∈ X.basicOpen (c.test G z a w b) := by
  let s := Set.range fun c : GraphEquationChart => c.test G z a w b
  have hs : Ideal.span s = ⊤ := graphEquationChart_span_eq_top G z a w b hJac
  have hc := iSup_basicOpen_of_span_eq_top U.val s hs
  rw [← hc] at hx
  obtain ⟨r, hr⟩ := Opens.mem_iSup.mp hx
  obtain ⟨⟨c, hc⟩, hmem⟩ := Opens.mem_iSup.mp hr
  change c.test G z a w b = r at hc
  refine ⟨c, ?_⟩
  rw [hc]
  exact hmem

/-- The actual graph ideal restricts to the corresponding principal Cartier
ideal on each nonempty graph basic open. -/
def graphEquationOnBasicOpen [IsIntegral X] (D : X.IdealSheafData) (G : Γ(X, U.val)[X])
    (z a w b : Γ(X, U.val)) (c : GraphEquationChart)
    (hideal : D.ideal U = Ideal.span {z - a, w - b})
    (hw : w ^ 2 = G.eval z) (hb : b ^ 2 = G.eval a) (hz : z - a ≠ 0) (hwb : w - b ≠ 0)
    (hne : Nonempty ↥(X.basicOpen (c.test G z a w b))) :
    LocalEquation D (X.affineBasicOpen (c.test G z a w b)) := by
  let t := c.test G z a w b
  let V := X.basicOpen t
  let phi : Γ(X, U.val) →+* Γ(X, V) := (X.presheaf.map (homOfLE (X.basicOpen_le t)).op).hom
  have hphi : Function.Injective phi :=
    @map_injective_of_isIntegral X _ V U.val (homOfLE (X.basicOpen_le t)) hne
  have hcoe : c.equation z a w b ≠ 0 := by
    let : Nonempty ↥V := hne
    have : Nontrivial Γ(X, U.val) := phi.domain_nontrivial
    cases c with
    | offFirst => exact one_ne_zero
    | offSecond => exact one_ne_zero
    | nonbranch => exact hz
    | branch => exact hwb
  refine ⟨phi (c.equation z a w b), ?_, ?_⟩
  · change phi (c.equation z a w b) ∈ nonZeroDivisors Γ(X, V)
    let : IsDomain Γ(X, V) := Function.Injective.isDomain
      (@Scheme.germToFunctionField X _ V hne).hom (@Scheme.germToFunctionField_injective X _ V hne)
    exact mem_nonZeroDivisors_iff_ne_zero.mpr ((map_ne_zero_iff phi hphi).mpr hcoe)
  · rw [← D.map_ideal_basicOpen U t, hideal, Ideal.map_span, Set.image_pair]
    exact graphEquationChart_span_eq_singleton phi c G z a w b hw hb
      (X.toRingedSpace.isUnit_res_basicOpen t)

#print axioms graphEquationChart_span_eq_top
#print axioms exists_graphEquationChart_mem
#print axioms graphEquationOnBasicOpen

end Scheme

end HartshorneC.DivisorConnection

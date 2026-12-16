module

public import HartshorneC.DivisorConnectionFrames
public import HartshorneC.DivisorConnectionDifferential

/-!
# Connection forms checked in a common function field

When sections on nonempty opens inject into the space of rational
differentials, the logarithmic change of frame can be checked there. A
single rational differential then gives a connection if subtracting the
logarithmic derivative of each local Cartier equation leaves a regular
local form.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Hom

namespace HartshorneC.DivisorConnection

universe u v w

set_option backward.isDefEq.respectTransparency false

variable {k K M : Type*} [CommRing k] [Field K] [Algebra k K]
  [AddCommGroup M] [Module K M] [Module k M]

/-- The logarithmic derivative of the quotient of two nonzero rational
functions is the difference of their logarithmic derivatives. -/
theorem rationalDlog_div (d : Derivation k K M) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    rationalDlog d (a / b) = rationalDlog d a - rationalDlog d b := by
  simp only [rationalDlog, div_eq_mul_inv, mul_inv_rev, inv_inv, d.leibniz,
    d.leibniz_inv, smul_add, smul_neg, neg_smul, smul_smul]
  have h₁ : b * a⁻¹ * (a * b⁻¹ ^ 2) = b⁻¹ := by field_simp [ha, hb]
  have h₂ : b * a⁻¹ * b⁻¹ = a⁻¹ := by field_simp [ha, hb]
  rw [h₁, h₂]
  abel

variable {Y S : Scheme.{u}} (f : Y ⟶ S)

local notation "Ω" => relativeDifferentials f
local notation "δ" => universalRelativeDerivation f

/-- A common reading of local functions and forms into a rational derivation.
Injectivity of the differential reading is what lets an identity checked at
the generic point give the corresponding identity on an open overlap. -/
structure RationalDifferentialReading (d : Derivation k K M) where
  functions (U : Y.Opens) (hU : Nonempty U) : Γ(Y, U) →+* K
  forms (U : Y.Opens) (hU : Nonempty U) : (Ω).val.obj (op U) →+ M
  injective (U : Y.Opens) (hU : Nonempty U) : Function.Injective (forms U hU)
  restrict_forms {U V : Y.Opens} (h : V ≤ U) (hU : Nonempty U) (hV : Nonempty V)
    (s : (Ω).val.obj (op U)) : forms V hV (restrictSection Ω h s) = forms U hU s
  smul (U : Y.Opens) (hU : Nonempty U) (a : Γ(Y, U)) (s : (Ω).val.obj (op U)) :
    forms U hU (a • s) = functions U hU a • forms U hU s
  derivative (U : Y.Opens) (hU : Nonempty U) (a : Γ(Y, U)) :
    forms U hU ((δ).d a) = d (functions U hU a)

/-- A rational form whose local Cartier logarithms subtract off the poles
induces a connection on the sheaf carrying the inverse Cartier frames. -/
def moduleConnectionOfRationalForms (F : Y.Modules) (d : Derivation k K M)
    (read : RationalDifferentialReading f d) {ι : Type v} (U : ι → Y.Opens) (hU : iSup U = ⊤)
    (hU' : ∀ i, Nonempty (U i)) (hij : ∀ i j, Nonempty ↥(U i ⊓ U j))
    (e : ∀ i, LocalFrame F (U i)) (l : ι → Kˣ) (g : ∀ i j, Γ(Y, U i ⊓ U j)ˣ)
    (alpha : M) (beta : ∀ i, (Ω).val.obj (op (U i)))
    (hframe : ∀ i j, FrameTransition F (e i) (e j) inf_le_left inf_le_right (g i j))
    (htrans : ∀ i j,
      read.functions (U i ⊓ U j) (hij i j) (g i j : Γ(Y, U i ⊓ U j)) =
        (l i : K) / (l j : K))
    (hbeta : ∀ i, read.forms (U i) (hU' i) (beta i) = alpha - rationalDlog d (l i : K)) :
    ModuleConnection f F := by
  apply moduleConnectionOfFrames f F U hU e beta g hframe
  intro i j
  unfold FormTransition
  let V := U i ⊓ U j
  let unit : Γ(Y, V)ˣ := g i j
  let hV : Nonempty V := hij i j
  have hs := read.smul V hV (↑unit⁻¹ : Γ(Y, V)) ((δ).d (unit : Γ(Y, V)))
  have hd := read.derivative V hV (unit : Γ(Y, V))
  have hi := read.restrict_forms (inf_le_left : V ≤ U i) (hU' i) hV (beta i)
  have hj := read.restrict_forms (inf_le_right : V ≤ U j) (hU' j) hV (beta j)
  apply read.injective V hV
  rw [map_add, hs, hd, hj, hi, hbeta i, hbeta j, map_units_inv]
  change alpha - rationalDlog d (l j : K) =
    alpha - rationalDlog d (l i : K) + rationalDlog d _
  rw [htrans, rationalDlog_div d (l i).ne_zero (l j).ne_zero]
  abel

#print axioms rationalDlog_div
#print axioms moduleConnectionOfRationalForms

end HartshorneC.DivisorConnection

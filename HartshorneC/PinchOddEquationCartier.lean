module

public import HartshorneC.PinchOddEquation
public import HartshorneC.PinchOddEquationDual

/-! The connection on a divisor line bundle gives an ambient lift of the divisor differential. -/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom CategoryTheory Opposite
open Stacks.Divisors Stacks.ClosedImmersion

namespace HartshorneC.PinchOdd

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option quotPrecheck false

variable {X S : Scheme.{u}} (p : X ⟶ S)
  (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
  (L : X.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  (nabla : ModuleConnection p L) (e : L ≅ divisorSheaf D)

local notation "i" => D.subschemeι
local notation "I" => idealSheaf (i).toLRSHom.toShHom
local notation "ιI" => idealSheafι (i).toLRSHom.toShHom
local notation "Ω" => relativeDifferentials p
local notation "η" => (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app Ω

/-- The ambient differential of a Cartier equation, corrected using the dual connection
so that it is linear on the ideal. -/
def cartierEquationDifferential : I ⟶ Ω :=
  idealEquationDifferential i p (cartierIdealConnection p D L nabla e)

/-- On local ideal sections the corrected Cartier differential is the
relative equation derivative minus the action of the dual connection. -/
theorem cartierEquationDifferential_app (V : X.Opens) (y : (I).val.obj (op V)) :
    (cartierEquationDifferential p D L nabla e).val.app (op V) y =
      (universalRelativeDerivation p).d ((ιI).val.app (op V) y) -
        (idealTensorAction i p).val.app (op V) ((cartierIdealConnection p D L nabla e).d (op V) y) :=
  by
    unfold cartierEquationDifferential
    exact idealEquationDifferential_app i p (cartierIdealConnection p D L nabla e) V y

/-- After pullback to the Cartier divisor, the correction vanishes and the map sends every
ideal section to the relative differential of its defining function. -/
theorem cartierEquationDifferential_restrict (V : X.Opens) (y : (I).val.obj (op V)) :
    (η).val.app (op V) ((cartierEquationDifferential p D L nabla e).val.app (op V) y) =
      (η).val.app (op V) ((universalRelativeDerivation p).d ((ιI).val.app (op V) y)) :=
  idealEquationDifferential_restrict i p (cartierIdealConnection p D L nabla e) V y

/-- The ideal of the zero scheme of a regular section of an invertible module with
connection has a linear map to relative differentials lifting its equation differential. -/
theorem exists_regularSectionEquationDifferential (nablaL : ModuleConnection p L)
    (s : L.sections) (hs : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s) :
    let j := (AlgebraicGeometry.zeroScheme X L (s.eval (op ⊤))).subschemeι
    let J := idealSheaf j.toLRSHom.toShHom
    let unit := (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app Ω
    ∃ α : J ⟶ Ω, ∀ (V : X.Opens) (y : J.val.obj (op V)),
      unit.val.app (op V) (α.val.app (op V) y) =
        unit.val.app (op V) ((universalRelativeDerivation p).d
          ((idealSheafι j.toLRSHom.toShHom).val.app (op V) y)) := by
  let j := (AlgebraicGeometry.zeroScheme X L (s.eval (op ⊤))).subschemeι
  let nj := regularSectionIdealConnection p L nablaL (s.eval (op ⊤))
    (injective_smul_res_of_isRegularSection L s hs)
  exact ⟨idealEquationDifferential j p nj, idealEquationDifferential_restrict j p nj⟩

#print axioms cartierEquationDifferential_restrict
#print axioms exists_regularSectionEquationDifferential

end HartshorneC.PinchOdd

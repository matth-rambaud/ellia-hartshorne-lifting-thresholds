module

public import HartshorneC.DivisorConnectionGluing

/-!
# Constructing a scheme connection from local frames and forms

The local connection with form `alpha` in a frame `e` is
`a e ↦ e ⊗ (d a + a alpha)`. The overlap condition for the two frames
`e_j = g e_i` is `alpha_j = alpha_i + g⁻¹ d g`. The resulting connection
is the standard Stacks `ModuleConnection`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Hom

namespace HartshorneC.DivisorConnection

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

variable {Y S : Scheme.{u}} (f : Y ⟶ S) (F : Y.Modules)

/-- A trivializing section on an open, expressed by its basis property on
all smaller opens. -/
structure LocalFrame (U : Y.Opens) where
  section' : F.val.obj (op U)
  bijective (V : Y.Opens) (hV : V ≤ U) :
    Function.Bijective (fun a : Γ(Y, V) => a • restrictSection F hV section')

namespace LocalFrame

variable {f F} {U : Y.Opens} (e : LocalFrame F U)

/-- The basis of the frame on a subopen. -/
abbrev basis {V : Y.Opens} (hV : V ≤ U) : F.val.obj (op V) :=
  restrictSection F hV e.section'

/-- The coordinate equivalence of a local frame. -/
def coordinateEquiv {V : Y.Opens} (hV : V ≤ U) : Γ(Y, V) ≃ₗ[Γ(Y, V)] F.val.obj (op V) :=
  LinearEquiv.ofBijective
    { toFun := fun a => a • e.basis hV
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a b => by rw [smul_eq_mul, mul_smul, RingHom.id_apply] } (e.bijective V hV)

@[simp] theorem coordinateEquiv_apply {V : Y.Opens} (hV : V ≤ U) (a : Γ(Y, V)) :
    e.coordinateEquiv hV a = a • e.basis hV := rfl

/-- The coefficient of a section relative to a local frame. -/
abbrev coordinate {V : Y.Opens} (hV : V ≤ U) (s : F.val.obj (op V)) : Γ(Y, V) :=
  (e.coordinateEquiv hV).symm s

@[simp] theorem coordinate_smul_basis {V : Y.Opens} (hV : V ≤ U) (a : Γ(Y, V)) :
    e.coordinate hV (a • e.basis hV) = a :=
  (e.coordinateEquiv hV).symm_apply_apply a

@[simp] theorem coordinate_basis {V : Y.Opens} (hV : V ≤ U) : e.coordinate hV (e.basis hV) = 1 := by
  simpa only [one_smul] using e.coordinate_smul_basis hV 1

theorem span_coordinate {V : Y.Opens} (hV : V ≤ U) (s : F.val.obj (op V)) :
    e.coordinate hV s • e.basis hV = s := (e.coordinateEquiv hV).apply_symm_apply s

@[simp] theorem restrict_basis {V W : Y.Opens} (hV : V ≤ U) (h : W ≤ V) :
    restrictSection F h (e.basis hV) = e.basis (h.trans hV) :=
  restrictSection_trans F hV h _

theorem restrict_coordinate {V W : Y.Opens} (hV : V ≤ U) (h : W ≤ V) (s : F.val.obj (op V)) :
    restrictFunction h (e.coordinate hV s) = e.coordinate (h.trans hV) (restrictSection F h s) := by
  apply (e.coordinateEquiv (h.trans hV)).injective
  rw [LinearEquiv.apply_symm_apply, coordinateEquiv_apply, ← e.restrict_basis hV h,
    ← restrictSection_smul, e.span_coordinate]

end LocalFrame

local notation "Ω" => relativeDifferentials f
local notation "T" => moduleConnectionTarget f F
local notation "δ" => universalRelativeDerivation f

/-- The universal relative derivative commutes with restriction. -/
theorem restrict_derivative {V W : Y.Opens} (h : W ≤ V) (a : Γ(Y, V)) :
    restrictSection Ω h ((δ).d a) = (δ).d (restrictFunction h a) :=
  ((δ).d_map (homOfLE h).op a).symm

private theorem restrict_connectionTmul {V W : Y.Opens} (h : W ≤ V) (s : F.val.obj (op V))
    (alpha : (Ω).val.obj (op V)) :
    restrictSection T h (connectionTmul f F (op V) s alpha) =
      connectionTmul f F (op W) (restrictSection F h s) (restrictSection Ω h alpha) :=
  connectionTmul_restrict f F (homOfLE h).op s alpha

private theorem connectionTmul_zero_right (V : Y.Opens) (s : F.val.obj (op V)) :
    connectionTmul f F (op V) s 0 = 0 := by
  have h := connectionTmul_add_right f F (op V) s 0 0
  apply add_left_cancel (a := connectionTmul f F (op V) s 0)
  simpa only [zero_add, add_zero] using h.symm

/-- The value of the connection with specified form in a local frame. -/
def frameValue {U V : Y.Opens} (e : LocalFrame F U) (alpha : (Ω).val.obj (op U))
    (hV : V ≤ U) (s : (F).val.obj (op V)) : (T).val.obj (op V) :=
  let a : Γ(Y, V) := e.coordinate hV s
  let beta : Γ(Ω, V) := (Ω).val.map (homOfLE hV).op alpha
  let da : Γ(Ω, V) := (δ).d (X := op V) a
  connectionTmul f F (op V) (e.basis hV) (da + a • beta)

/-- A frame and a regular connection form give a local `ModuleConnection`
operator on every subopen of the trivializing open. -/
def localConnectionOfFrame {U : Y.Opens} (e : LocalFrame F U) (alpha : (Ω).val.obj (op U)) :
    LocalModuleConnection f F U where
  d V hV :=
    { toFun := frameValue f F e alpha hV
      map_zero' := by
        simp only [frameValue, map_zero, zero_smul, zero_add, connectionTmul_zero_right]
      map_add' s t := by
        simp only [frameValue, map_add, add_smul]
        rw [← connectionTmul_add_right f F (op V)]
        congr 1
        abel }
  restrict_d {V W} hV h s := by
    change restrictSection T h (frameValue f F e alpha hV s) =
      frameValue f F e alpha (h.trans hV) (restrictSection F h s)
    rw [frameValue, frameValue, restrict_connectionTmul, e.restrict_basis]
    apply congrArg (connectionTmul f F (op W) (e.basis (h.trans hV)))
    change restrictSection Ω h ((δ).d (e.coordinate hV s) +
        e.coordinate hV s • restrictSection Ω hV alpha) =
      (δ).d (e.coordinate (h.trans hV) (restrictSection F h s)) +
        e.coordinate (h.trans hV) (restrictSection F h s) • restrictSection Ω (h.trans hV) alpha
    rw [restrictSection_add Ω h, restrictSection_smul Ω h, restrict_derivative f h,
      e.restrict_coordinate, restrictSection_trans]
  leibniz V hV b s := by
    let a : Γ(Y, V) := e.coordinate hV s
    let beta : (Ω).val.obj (op V) := restrictSection Ω hV alpha
    have ha : e.coordinate hV (b • s) = b * a := (e.coordinateEquiv hV).symm.map_smul b s
    have hs : a • e.basis hV = s := e.span_coordinate hV s
    change frameValue f F e alpha hV (b • s) =
      b • frameValue f F e alpha hV s + connectionTmul f F (op V) s ((δ).d b)
    change connectionTmul f F (op V) (e.basis hV)
      ((δ).d (e.coordinate hV (b • s)) + e.coordinate hV (b • s) • beta) =
        b • connectionTmul f F (op V) (e.basis hV) ((δ).d a + a • beta) +
          connectionTmul f F (op V) s ((δ).d b)
    rw [ha, (δ).d_mul, mul_smul]
    calc
      _ = connectionTmul f F (op V) (e.basis hV)
          (b • ((δ).d a + a • beta) + a • (δ).d b) := by
        congr 1
        rw [smul_add]
        abel
      _ = _ := by
        rw [connectionTmul_add_right f F (op V), connectionTmul_smul_right f F (op V) b,
          connectionTmul_smul_right f F (op V) a,
          ← connectionTmul_smul_left f F (op V) a, hs]

@[simp] theorem localConnectionOfFrame_basis {U V : Y.Opens} (e : LocalFrame F U)
    (alpha : (Ω).val.obj (op U)) (hV : V ≤ U) :
    (localConnectionOfFrame f F e alpha).d V hV (e.basis hV) =
      connectionTmul f F (op V) (e.basis hV)
        (restrictSection (Y := Y) (V := U) (W := V) Ω hV alpha) := by
  change frameValue f F e alpha hV (e.basis hV) = _
  simp only [frameValue, e.coordinate_basis, (δ).d_one, zero_add, one_smul]

/-- If `g` relates two local frames, the difference between their local forms
must be `g⁻¹ d g`. This statement reads it on any common subopen. -/
theorem localConnectionOfFrame_eq_of_transition {U U' V : Y.Opens}
    (e : LocalFrame F U) (e' : LocalFrame F U') (alpha : (Ω).val.obj (op U))
    (alpha' : (Ω).val.obj (op U')) (h : V ≤ U) (h' : V ≤ U') (g : Γ(Y, V)ˣ)
    (hframe : e'.basis h' = (g : Γ(Y, V)) • e.basis h)
    (hform : restrictSection Ω h' alpha' =
      restrictSection Ω h alpha + (↑g⁻¹ : Γ(Y, V)) • (δ).d (g : Γ(Y, V)))
    (s : F.val.obj (op V)) :
    (localConnectionOfFrame f F e alpha).d V h s =
      (localConnectionOfFrame f F e' alpha').d V h' s := by
  let n := localConnectionOfFrame f F e alpha
  let n' := localConnectionOfFrame f F e' alpha'
  have he : n.d V h (e'.basis h') = n'.d V h' (e'.basis h') := by
    have hl := n.leibniz V h (g : Γ(Y, V)) (e.basis h)
    unfold n at hl
    rw [← hframe, localConnectionOfFrame_basis] at hl
    change (localConnectionOfFrame f F e alpha).d V h (e'.basis h') = _
    unfold n'
    rw [hl, localConnectionOfFrame_basis, hform, connectionTmul_add_right, hframe,
      connectionTmul_smul_left, connectionTmul_smul_left, connectionTmul_smul_right,
      smul_smul, Units.mul_inv, one_smul]
  have hs := e'.span_coordinate h' s
  change n.d V h s = n'.d V h' s
  rw [← hs, n.leibniz, n'.leibniz, he]

/-- The change of trivializing section on a common subopen. -/
def FrameTransition {U U' V : Y.Opens} (e : LocalFrame F U) (e' : LocalFrame F U')
    (h : V ≤ U) (h' : V ≤ U') (g : Γ(Y, V)ˣ) : Prop :=
  e'.basis h' = (g : Γ(Y, V)) • e.basis h

/-- The associated change of connection form on the common subopen. -/
def FormTransition {U U' V : Y.Opens} (alpha : (Ω).val.obj (op U))
    (alpha' : (Ω).val.obj (op U')) (h : V ≤ U) (h' : V ≤ U') (g : Γ(Y, V)ˣ) : Prop :=
  restrictSection Ω h' alpha' = restrictSection Ω h alpha +
    (↑g⁻¹ : Γ(Y, V)) • (δ).d (g : Γ(Y, V))

/-- Frame forms on an open cover satisfying the logarithmic-derivative
transition condition construct a genuine Stacks connection. -/
def moduleConnectionOfFrames {ι : Type v} (U : ι → Y.Opens) (hU : iSup U = ⊤)
    (e : ∀ i, LocalFrame F (U i)) (alpha : ∀ i, (Ω).val.obj (op (U i)))
    (g : ∀ i j, Γ(Y, U i ⊓ U j)ˣ)
    (hframe : ∀ i j, FrameTransition F (e i) (e j) inf_le_left inf_le_right (g i j))
    (hform : ∀ i j, FormTransition f (alpha i) (alpha j) inf_le_left inf_le_right (g i j)) :
    ModuleConnection f F := by
  apply glueModuleConnection f F U hU (fun i => localConnectionOfFrame f F (e i) (alpha i))
  intro i j V hi hj s
  let h : V ≤ U i ⊓ U j := le_inf hi hj
  let gV : Γ(Y, V)ˣ := Units.map (Y.presheaf.map (homOfLE h).op).hom.toMonoidHom (g i j)
  have he := hframe i j
  unfold FrameTransition at he
  have hframe' := congrArg (restrictSection F h) he
  simp only [(e i).restrict_basis, (e j).restrict_basis, restrictSection_smul] at hframe'
  have ha := hform i j
  unfold FormTransition at ha
  have hform' := congrArg (restrictSection Ω h) ha
  simp only [restrictSection_trans, restrictSection_add, restrictSection_smul, restrict_derivative] at hform'
  exact localConnectionOfFrame_eq_of_transition f F (e i) (e j) (alpha i) (alpha j)
    hi hj gV hframe' hform' s

#print axioms localConnectionOfFrame
#print axioms localConnectionOfFrame_eq_of_transition
#print axioms moduleConnectionOfFrames

end HartshorneC.DivisorConnection

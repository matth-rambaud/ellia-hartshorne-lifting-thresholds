module

public import HartshorneC.DivisorConnectionFrames
public import StacksFrontier.AlgebraicGeometry.NormInvertible.Trivialization
public import StacksFrontier.AlgebraicGeometry.NormInvertible.TensorPowerGenerator
public import StacksFrontier.AlgebraicGeometry.TensorPowerTrivialize.GeneralModule
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Basic
public import HartshorneC.IncidenceGraphTwistCancel
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorSheafBraidingSections

/-! Connections on a tensor product and on characteristic-divisible tensor powers. -/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom CategoryTheory Opposite TopologicalSpace
open Stacks.SheafOfModules
open Stacks.SheafOfModules.TensorGenerator
open Stacks.SheafOfModules.TensorStalkRingedSpace
open scoped TensorProduct

namespace HartshorneC.PinchOdd

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {X S : Scheme.{u}} (f : X ⟶ S)

open HartshorneC.DivisorConnection

private abbrev Gen (M : X.Modules) (U : X.Opens) :=
  GeneratorSections X.toRingedSpace M U

private def frameOfGenerator {A : X.Modules} {U : X.Opens} (s : Gen A U) :
    LocalFrame A U := ⟨s.val, s.property⟩

private abbrev hRing := (structureSheafRing X.toRingedSpace).property

private theorem connectionTmul_bijective {A : X.Modules} {U : X.Opens} (s : Gen A U) :
    Function.Bijective (connectionTmul f A (op U) s.val) := by
  let Ω := relativeDifferentials f
  let e := overIsoOfGenerator A s
  let iso := tensorSheafBraiding X.presheaf (hRing (X := X)) Ω A
  let b := ((SheafOfModules.forget X.ringCatSheaf ⋙
    PresheafOfModules.evaluation _ (op U)).mapIso iso).toLinearEquiv
  let t := tensorSectionsEquiv X.presheaf (hRing (X := X)) U Ω A e
  have he : generator X.presheaf (hRing (X := X)) U A e = s.val :=
    overIsoSection_overIsoOfGenerator A s
  have ht (a : Ω.val.obj (op U)) : connectionTmul f A (op U) s.val a = b (t a) := by
    change connectionTmul f A (op U) s.val a = iso.hom.val.app (op U) (t a)
    unfold t
    rw [tensorSectionsEquiv_apply, he, tensorSheafBraiding_tensorSectionsAt]
    exact tensorSheafificationUnit_app_eq_tensorSectionsAt
      ⟨X.presheaf, X.toRingedSpace.IsSheaf⟩ (op U) A Ω s.val a
  rw [show connectionTmul f A (op U) s.val = b ∘ t from funext ht]
  exact b.bijective.comp t.bijective

private def connectionForm {A : X.Modules} {U : X.Opens} (nabla : ModuleConnection f A)
    (s : Gen A U) : (relativeDifferentials f).val.obj (op U) :=
  (connectionTmul_bijective f s).surjective (nabla.d (op U) s.val) |>.choose

private theorem connectionForm_spec {A : X.Modules} {U : X.Opens} (nabla : ModuleConnection f A)
    (s : Gen A U) :
    connectionTmul f A (op U) s.val (connectionForm f nabla s) = nabla.d (op U) s.val :=
  (connectionTmul_bijective f s).surjective (nabla.d (op U) s.val) |>.choose_spec

private theorem connectionForm_restrict {A : X.Modules} {U V : X.Opens} (nabla : ModuleConnection f A)
    (s : Gen A U) (h : V ≤ U) :
    restrictSection (relativeDifferentials f) h (connectionForm f nabla s) =
      connectionForm f nabla (generatorRestrict A h s) := by
  apply (connectionTmul_bijective f (generatorRestrict A h s)).injective
  change connectionTmul f A (op V) (restrictSection A h s.val)
    (restrictSection (relativeDifferentials f) h (connectionForm f nabla s)) = _
  rw [← connectionTmul_restrict f A (homOfLE h).op, connectionForm_spec, nabla.d_restrict,
    connectionForm_spec]
  rfl

private abbrev dlog {U : X.Opens} (g : Γ(X, U)ˣ) :
    (relativeDifferentials f).val.obj (op U) :=
  (↑g⁻¹ : Γ(X, U)) • (universalRelativeDerivation f).d (g : Γ(X, U))

private theorem dlog_mul {U : X.Opens} (g h : Γ(X, U)ˣ) :
    dlog f (g * h) = dlog f g + dlog f h := by
  have cancel (a b : Γ(X, U)ˣ) : (↑((a * b)⁻¹) : Γ(X, U)) * ↑a = ↑b⁻¹ :=
    congrArg Units.val (by simp [mul_comm] : (a * b)⁻¹ * a = b⁻¹)
  have hc := cancel h g
  rw [mul_comm h g] at hc
  change (↑((g * h)⁻¹) : Γ(X, U)) • (universalRelativeDerivation f).d (X := op U) (g.val * h.val) = _
  rw [(universalRelativeDerivation f).d_mul, smul_add, smul_smul, smul_smul,
    cancel, hc, add_comm]

private theorem connectionForm_transition {A : X.Modules} {U : X.Opens} (nabla : ModuleConnection f A)
    (s t : Gen A U) :
    connectionForm f nabla t = connectionForm f nabla s +
      dlog f (generatorRatioUnit A U s t) := by
  let g : Γ(X, U)ˣ := generatorRatioUnit A U s t
  have hg : t.val = g.val • s.val :=
    (generatorRatio_spec A U s t).trans
      (congrArg (fun r : Γ(X, U) => r • s.val) (generatorRatioUnit_val A U s t).symm)
  have hd : g.val • dlog f g = (universalRelativeDerivation f).d (X := op U) g.val := by
    unfold dlog
    rw [smul_smul, Units.mul_inv, one_smul]
  apply (connectionTmul_bijective f t).injective
  rw [connectionForm_spec, connectionTmul_add_right, hg, nabla.leibniz, ← connectionForm_spec f nabla s,
    connectionTmul_smul_left, connectionTmul_smul_left,
    ← connectionTmul_smul_right f A (op U) g.val s.val (dlog f g), hd]

private theorem logarithmicDifferential_pow {U : X.Opens} (g : Γ(X, U)ˣ) (n : ℕ) :
    dlog f (g ^ n) =
      n • dlog f g := by
  induction n with
  | zero =>
      rw [pow_zero, zero_nsmul]
      simp only [dlog, inv_one, Units.val_one, (universalRelativeDerivation f).d_one, smul_zero]
  | succ n ih => rw [pow_succ, dlog_mul, ih, succ_nsmul]

private theorem logarithmicDifferential_pow_eq_zero {U : X.Opens} (g : Γ(X, U)ˣ)
    (n : ℕ) (hn : (n : Γ(X, U)) = 0) : dlog f (g ^ n) = 0 := by
  rw [logarithmicDifferential_pow, ← Nat.cast_smul_eq_nsmul (Γ(X, U)), hn, zero_smul]

open Stacks.Ample
open Stacks.AlgebraicGeometry.HyperplaneTwistSequence

private def transition {ι : Type v} {A : X.Modules} (U : ι → X.Opens)
    (a : ∀ i, Gen A (U i)) (i j : ι) : Γ(X, U i ⊓ U j)ˣ :=
  generatorRatioUnit A _ (generatorRestrict A inf_le_left (a i))
    (generatorRestrict A inf_le_right (a j))

private theorem frameOfGenerator_transition {ι : Type v} {A : X.Modules} (U : ι → X.Opens)
    (a : ∀ i, Gen A (U i)) (i j : ι) :
    FrameTransition A (frameOfGenerator (a i)) (frameOfGenerator (a j))
      inf_le_left inf_le_right (transition U a i j) := by
  let s := generatorRestrict A (inf_le_left : U i ⊓ U j ≤ U i) (a i)
  let t := generatorRestrict A (inf_le_right : U i ⊓ U j ≤ U j) (a j)
  change t.val = (generatorRatioUnit A _ s t).val • s.val
  rw [generatorRatioUnit_val]
  exact generatorRatio_spec A _ s t

private theorem connectionForm_transitionOn {ι : Type v} {A : X.Modules}
    (nabla : ModuleConnection f A) (U : ι → X.Opens) (a : ∀ i, Gen A (U i)) (i j : ι) :
    FormTransition f (connectionForm f nabla (a i)) (connectionForm f nabla (a j))
      inf_le_left inf_le_right (transition U a i j) := by
  unfold FormTransition
  rw [connectionForm_restrict, connectionForm_restrict]
  exact connectionForm_transition f nabla _ _

private theorem exists_generator (A : X.Modules) [IsInvertibleModule X A] (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ Nonempty (Gen A U) := by
  obtain ⟨U, hx, a, ha⟩ := exists_bijective_smul_of_isInvertible (X := X.toRingedSpace) A x
  exact ⟨U, hx, ⟨a, ha⟩⟩

private theorem exists_common_generator (A B : X.Modules)
    [IsInvertibleModule X A] [IsInvertibleModule X B] (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ Nonempty (Gen A U × Gen B U) := by
  obtain ⟨U, hx, ⟨a⟩⟩ := exists_generator A x
  obtain ⟨V, hy, ⟨b⟩⟩ := exists_generator B x
  exact ⟨U ⊓ V, ⟨hx, hy⟩, ⟨generatorRestrict A inf_le_left a,
    generatorRestrict B inf_le_right b⟩⟩

private theorem transition_tensor {ι : Type v} {A B : X.Modules} (U : ι → X.Opens)
    (a : ∀ i, Gen A (U i)) (b : ∀ i, Gen B (U i)) (i j : ι) :
    transition U (fun i => tmulGenerator (a i) (b i)) i j =
      transition U a i j * transition U b i j := by
  unfold transition
  rw [tmulGenerator_restrict, tmulGenerator_restrict, generatorRatioUnit_tmulGenerator]

/-- The tensor product of two invertible modules with relative connections has a relative
connection. Its local connection form in a tensor frame is the sum of the two local forms. -/
def tensorConnection (A B : X.Modules) [IsInvertibleModule X A] [IsInvertibleModule X B]
    (nablaA : ModuleConnection f A) (nablaB : ModuleConnection f B) :
    ModuleConnection f (Stacks.RelativeVeryAmple.tensorModules X A B) := by
  classical
  have h := exists_common_generator A B
  choose U hx gen using h
  let a (i : X) := (gen i).some.1
  let b (i : X) := (gen i).some.2
  let c (i : X) := tmulGenerator (a i) (b i)
  have hc : iSup U = ⊤ := top_unique fun _ _ => Opens.mem_iSup.mpr ⟨_, hx _⟩
  refine moduleConnectionOfFrames f _ U hc (fun i => frameOfGenerator (c i))
    (fun i => connectionForm f nablaA (a i) + connectionForm f nablaB (b i)) (transition U c)
    (frameOfGenerator_transition U c) ?_
  intro i j
  have ha := connectionForm_transitionOn f nablaA U a i j
  have hb := connectionForm_transitionOn f nablaB U b i j
  unfold FormTransition at ha hb ⊢
  change _ = _ + dlog f (transition U c i j)
  rw [restrictSection_add, restrictSection_add, ha, hb, transition_tensor U a b, dlog_mul]
  abel

private def amplePowerGenerator (B : X.Modules) [IsInvertibleModule X B]
    {U : X.Opens} (s : Gen B U) (n : ℕ) :
    Gen (tensorPowModule X B n) U := by
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf (hRing (X := X)) B :=
    (show IsInvertibleModule X B from inferInstance).toAlgebraicGeometry
  let cmp : Invertible.tensorPowerModule' B (n : ℤ) ≅ tensorPowModule X B n :=
    eqToIso (C := X.Modules) (Invertible.tensorPower_eq_tensorPower
      X.presheaf (hRing (X := X)) B (n : ℤ)) ≪≫
      Stacks.PowerFamilyBridge.tensorPowerIsoTensorPow X.presheaf (hRing (X := X)) B (n : ℤ)
  exact generatorMapIso cmp U (tensorPowerGenerator B s n)

private theorem transition_amplePowerGenerator {ι : Type v} (B : X.Modules) [IsInvertibleModule X B]
    (U : ι → X.Opens) (b : ∀ i, Gen B (U i)) (n : ℕ) (i j : ι) :
    transition U (fun i => amplePowerGenerator B (b i) n) i j = (transition U b i j) ^ n := by
  unfold transition amplePowerGenerator
  rw [← generatorMapIso_restrict, ← generatorMapIso_restrict, generatorRatioUnit_mapIso,
    tensorPowerGenerator_restrict, tensorPowerGenerator_restrict,
    generatorRatioUnit_tensorPowerGenerator]

/-- An invertible module raised to a tensor exponent that vanishes in the structure sheaf
has a relative connection in which the tensor powers of the local frames are horizontal. -/
def tensorPowerConnection (B : X.Modules) [IsInvertibleModule X B] (n : ℕ)
    (hn : ∀ U : X.Opens, (n : Γ(X, U)) = 0) :
    ModuleConnection f (tensorPowModule X B n) := by
  classical
  choose U hx gen using exists_generator B
  let b (i : X) := (gen i).some
  let c (i : X) := amplePowerGenerator B (b i) n
  have hc : iSup U = ⊤ := top_unique fun _ _ => Opens.mem_iSup.mpr ⟨_, hx _⟩
  refine moduleConnectionOfFrames f _ U hc (fun i => frameOfGenerator (c i))
    (fun _ => 0) (transition U c) (frameOfGenerator_transition U c) ?_
  intro i j
  unfold FormTransition
  change _ = _ + dlog f (transition U c i j)
  have hz {V W : X.Opens} (h : W ≤ V) :
      restrictSection (relativeDifferentials f) h 0 = 0 :=
    ((relativeDifferentials f).val.map (homOfLE h).op).hom.map_zero
  rw [hz, hz, zero_add, transition_amplePowerGenerator B U b,
    logarithmicDifferential_pow_eq_zero f _ n (hn _)]

/-- Twisting relative to an exponent that vanishes in the structure sheaf preserves the
existence of a relative connection. -/
def twistConnection (A B : X.Modules) [IsInvertibleModule X A] [IsInvertibleModule X B]
    (nabla : ModuleConnection f A) (n : ℕ) (hn : ∀ U : X.Opens, (n : Γ(X, U)) = 0) :
    ModuleConnection f (twistModule X B A n) :=
  tensorConnection f A _ nabla (tensorPowerConnection f B n hn)

/-- On an open cover with inverse transition units, negating the connection forms gives
a connection on the dual system of frames. -/
def connectionOfInverseTransitions {ι : Type v} {A B : X.Modules}
    (nabla : ModuleConnection f A) (U : ι → X.Opens) (hU : iSup U = ⊤)
    (a : ∀ i, GeneratorSections X.toRingedSpace A (U i))
    (b : ∀ i, GeneratorSections X.toRingedSpace B (U i))
    (h : ∀ i j, generatorRatioUnit B (U i ⊓ U j)
      (generatorRestrict B inf_le_left (b i)) (generatorRestrict B inf_le_right (b j)) =
      (generatorRatioUnit A (U i ⊓ U j)
        (generatorRestrict A inf_le_left (a i)) (generatorRestrict A inf_le_right (a j)))⁻¹) :
    ModuleConnection f B := by
  have htrans (i j : ι) : transition U b i j = (transition U a i j)⁻¹ := h i j
  have hneg {V : X.Opens} (g : Γ(X, V)ˣ) : dlog f g⁻¹ = -dlog f g := by
    rw [eq_neg_iff_add_eq_zero, ← dlog_mul, inv_mul_cancel]
    simp only [dlog, inv_one, Units.val_one, (universalRelativeDerivation f).d_one, smul_zero]
  refine moduleConnectionOfFrames f B U hU (fun i => frameOfGenerator (b i))
    (fun i => -connectionForm f nabla (a i)) (transition U b) (frameOfGenerator_transition U b) ?_
  intro i j
  have ha := connectionForm_transitionOn f nabla U a i j
  unfold FormTransition at ha ⊢
  change _ = _ + dlog f (transition U b i j)
  have hn {V W : X.Opens} (hVW : W ≤ V) (w : (relativeDifferentials f).val.obj (op V)) :
      restrictSection (relativeDifferentials f) hVW (-w) =
        -restrictSection (relativeDifferentials f) hVW w :=
    ((relativeDifferentials f).val.map (homOfLE hVW).op).hom.map_neg w
  rw [hn, hn, ha, htrans, hneg, neg_add]

/-- The relative connection form in a chosen generator. -/
def generatorConnectionForm {A : X.Modules} {U : X.Opens} (nabla : ModuleConnection f A)
    (b : GeneratorSections X.toRingedSpace A U) : (relativeDifferentials f).val.obj (op U) :=
  connectionForm f nabla b

theorem generatorConnectionForm_spec {A : X.Modules} {U : X.Opens} (nabla : ModuleConnection f A)
    (b : GeneratorSections X.toRingedSpace A U) :
    nabla.d (op U) b.val = connectionTmul f A (op U) b.val (generatorConnectionForm f nabla b) :=
  (connectionForm_spec f nabla b).symm

/-- The primal connection and the glued inverse-transition connection have
opposite forms in their paired generators. -/
theorem inverseTransitionConnection_generator_forms {ι : Type v} {A B : X.Modules}
    (nabla : ModuleConnection f A) (U : ι → X.Opens) (hU : iSup U = ⊤)
    (a : ∀ i, GeneratorSections X.toRingedSpace A (U i))
    (b : ∀ i, GeneratorSections X.toRingedSpace B (U i))
    (h : ∀ i j, generatorRatioUnit B (U i ⊓ U j)
      (generatorRestrict B inf_le_left (b i)) (generatorRestrict B inf_le_right (b j)) =
      (generatorRatioUnit A (U i ⊓ U j)
        (generatorRestrict A inf_le_left (a i)) (generatorRestrict A inf_le_right (a j)))⁻¹)
    (i : ι) :
    (connectionOfInverseTransitions f nabla U hU a b h).d (op (U i)) (b i).val =
      connectionTmul f B (op (U i)) (b i).val (-generatorConnectionForm f nabla (a i)) := by
  unfold connectionOfInverseTransitions moduleConnectionOfFrames
  rw [glueModuleConnection_d _ _ _ _ _ _ i (U i) le_rfl]
  change frameValue f B (frameOfGenerator (b i)) (-connectionForm f nabla (a i)) le_rfl
      (b i).val = _
  have hb : (frameOfGenerator (b i)).basis (le_rfl : U i ≤ U i) = (b i).val :=
    restrictSection_refl B (b i).val
  have hc : (frameOfGenerator (b i)).coordinate (le_rfl : U i ≤ U i) (b i).val = 1 :=
    hb ▸ (frameOfGenerator (b i)).coordinate_basis le_rfl
  change connectionTmul f B (op (U i)) ((frameOfGenerator (b i)).basis le_rfl)
    ((universalRelativeDerivation f).d ((frameOfGenerator (b i)).coordinate le_rfl (b i).val) +
      (frameOfGenerator (b i)).coordinate le_rfl (b i).val •
        restrictSection (relativeDifferentials f) le_rfl (-connectionForm f nabla (a i))) = _
  rw [hb, hc, restrictSection_refl, (universalRelativeDerivation f).d_one, one_smul, zero_add]
  rfl

#print axioms inverseTransitionConnection_generator_forms

#print axioms tensorConnection
#print axioms tensorPowerConnection
#print axioms twistConnection
#print axioms connectionOfInverseTransitions

end HartshorneC.PinchOdd

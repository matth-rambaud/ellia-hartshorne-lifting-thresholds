module

public import HartshorneC.DivisorLegendreDifferentialOverlap
public import HartshorneC.DivisorLegendreDifferentialLocal
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Gluing the normalized relative differential on the Legendre cubic. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.ModuliEllipticCurves.Weierstrass

namespace HartshorneC.DivisorLegendre

universe u

variable {R : Type u} [CommRing R] (param : R)

local notation "C" => IncidenceLegendre.curve param
local notation "E" => projOf C
local notation "f" => legendreMap param
local notation "Ω" => Scheme.Hom.relativeDifferentials f

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Restriction in the relative differential sheaf. -/
abbrev resDifferential {U V : (E).Opens} (h : U ≤ V) :
    Γ(Ω, V) →+ Γ(Ω, U) :=
  ((Ω).presheaf.map (homOfLE h).op).hom

theorem resDifferential_smul {U V : (E).Opens} (h : U ≤ V) (a : Γ(E, V)) (s : Γ(Ω, V)) :
    resDifferential param h (a • s) = resFunction h a • resDifferential param h s :=
  Scheme.Modules.map_smul Ω (homOfLE h) a s

@[simp] theorem resDifferential_d {U V : (E).Opens} (h : U ≤ V) (a : Γ(E, V)) :
    resDifferential param h (dSection param a) = dSection param (resFunction h a) :=
  ((Scheme.Hom.universalRelativeDerivation f).d_map (homOfLE h).op a).symm

theorem resDifferential_comp {U V W : (E).Opens} (h : U ≤ V) (h' : V ≤ W) (s : Γ(Ω, W)) :
    resDifferential param h (resDifferential param h' s) = resDifferential param (h.trans h') s := by
  change (Ω).presheaf.map _ ((Ω).presheaf.map _ _) = (Ω).presheaf.map _ _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem overlap_formula {u z v : Γ(E, overlapOpen param)} (hv : z * v = 1) :
    z • dSection param (u * v) = dSection param u - (u * v) • dSection param z := by
  have hz : z • dSection param v = -(v • dSection param z) := by
    have h := dSection_mul param z v
    rw [hv, dSection_one] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  calc
    z • dSection param (u * v) = (z * v) • dSection param u + u • (z • dSection param v) := by
      rw [dSection_mul]
      module
    _ = dSection param u - (u * v) • dSection param z := by
      rw [hv, one_smul, hz, smul_neg, smul_smul, sub_eq_add_neg]

/-- The locally normalized sections agree on the overlap. -/
theorem affine_form_eq_infinity_form (hΔ : IsUnit (C).Δ)
    {wA : Γ(Ω, affineOpen param)} {wI : Γ(Ω, infinityOpen param)}
    (hwA : affineY param • wA = dSection param (affineX param))
    (hwI : infinityPartialX param • wI =
        (2 : Γ(E, infinityOpen param)) • dSection param (infinityZ param) ∧
      infinityPartialZ param • wI = -(2 : Γ(E, infinityOpen param)) • dSection param (infinityX param)) :
    resDifferential param (inf_le_left : overlapOpen param ≤ affineOpen param) wA =
      resDifferential param (inf_le_right : overlapOpen param ≤ infinityOpen param) wI := by
  let l : overlapOpen param ≤ affineOpen param := inf_le_left
  let r : overlapOpen param ≤ infinityOpen param := inf_le_right
  let v := resFunction l (affineY param)
  let u := resFunction r (infinityX param)
  let z := resFunction r (infinityZ param)
  let a := resFunction r (infinityPartialX param)
  let b := resFunction r (infinityPartialZ param)
  obtain ⟨hx, hv⟩ : resFunction l (affineX param) = u * v ∧ z * v = 1 :=
    overlap_coordinate_change param
  have hA := congrArg (resDifferential param l) hwA
  rw [resDifferential_smul, resDifferential_d, hx] at hA
  have hAs : resDifferential param l wA = z • dSection param (u * v) := by
    change v • resDifferential param l wA = _ at hA
    rw [← hA, smul_smul, hv, one_smul]
  have hspan : Ideal.span {a, b} = ⊤ := by
    have h := congrArg (Ideal.map (resFunction r)) (infinity_jacobian param hΔ)
    simpa only [Ideal.map_top, Ideal.map_span, Set.image_pair, a, b] using h
  have he : u * a + z * b = -(2 * z) := by
    have h := congrArg (resFunction r) (infinity_euler param)
    simpa only [map_add, map_mul, map_neg, map_ofNat] using h
  have hd : a • dSection param u + b • dSection param z = 0 := by
    have h := congrArg (resDifferential param r) (infinity_differential_relation param)
    simpa only [map_add, resDifferential_smul, resDifferential_d, map_zero] using h
  have hIa : a • resDifferential param r wI = (2 : Γ(E, overlapOpen param)) • dSection param z := by
    have h := congrArg (resDifferential param r) hwI.1
    simpa only [resDifferential_smul, resDifferential_d, map_ofNat] using h
  have hIb : b • resDifferential param r wI = -(2 : Γ(E, overlapOpen param)) • dSection param u := by
    have h := congrArg (resDifferential param r) hwI.2
    simpa only [resDifferential_smul, resDifferential_d, map_neg, map_ofNat] using h
  change resDifferential param l wA = resDifferential param r wI
  rw [hAs, overlap_formula param hv]
  exact infinity_normalization_on_overlap hspan hv he hd hIa hIb

/-- The normalized pair glues to a global regular differential. The affine
restriction satisfies y ω = dx, and the infinity restriction satisfies its
two Jacobian identities. -/
theorem exists_global_form (hΔ : IsUnit (C).Δ) :
    ∃ ω : Γ(Ω, ⊤),
      affineY param • resDifferential param (le_top : affineOpen param ≤ ⊤) ω =
        dSection param (affineX param) ∧
      infinityPartialX param • resDifferential param (le_top : infinityOpen param ≤ ⊤) ω =
        (2 : Γ(E, infinityOpen param)) • dSection param (infinityZ param) ∧
      infinityPartialZ param • resDifferential param (le_top : infinityOpen param ≤ ⊤) ω =
        -(2 : Γ(E, infinityOpen param)) • dSection param (infinityX param) := by
  obtain ⟨wA, hwA, -⟩ := existsUnique_affine_form param hΔ
  obtain ⟨wI, hwI, -⟩ := existsUnique_infinity_form param hΔ
  have hAI := affine_form_eq_infinity_form param hΔ hwA.1 hwI
  let U : Bool → (E).Opens := fun b => cond b (infinityOpen param) (affineOpen param)
  let s : ∀ b, Γ(Ω, U b)
    | false => wA
    | true => wI
  let F : TopCat.Sheaf AddCommGrpCat.{u} (E).carrier := (SheafOfModules.toSheaf (E).ringCatSheaf).obj Ω
  have hcover : ⊤ ≤ iSup U := by
    rw [← affineOpen_sup_infinityOpen param, sup_le_iff]
    exact ⟨le_iSup U false, le_iSup U true⟩
  have hcompat : TopCat.Presheaf.IsCompatible F.obj U s := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact hAI
    · let h : infinityOpen param ⊓ affineOpen param ≤ overlapOpen param := (inf_comm _ _).le
      have hh := congrArg (resDifferential param h) hAI.symm
      change resDifferential param (inf_le_left : infinityOpen param ⊓ affineOpen param ≤ _) wI =
        resDifferential param (inf_le_right : infinityOpen param ⊓ affineOpen param ≤ _) wA
      exact (resDifferential_comp param h
        (inf_le_right : overlapOpen param ≤ infinityOpen param) wI).symm.trans
        (hh.trans (resDifferential_comp param h (inf_le_left : overlapOpen param ≤ affineOpen param) wA))
    · rfl
  obtain ⟨ω, hω, -⟩ := F.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) hcover s hcompat
  have ha : resDifferential param (le_top : affineOpen param ≤ ⊤) ω = wA := hω false
  have hi : resDifferential param (le_top : infinityOpen param ≤ ⊤) ω = wI := hω true
  exact ⟨ω, ha ▸ hwA.1, hi ▸ hwI⟩

/-- The normalized global regular differential of the Legendre cubic. -/
def globalForm (hΔ : IsUnit (C).Δ) : Γ(Ω, ⊤) :=
  (exists_global_form param hΔ).choose

theorem globalForm_affine (hΔ : IsUnit (C).Δ) :
    affineY param • resDifferential param (le_top : affineOpen param ≤ ⊤) (globalForm param hΔ) =
      dSection param (affineX param) :=
  (exists_global_form param hΔ).choose_spec.1

#print axioms affine_form_eq_infinity_form
#print axioms exists_global_form

end HartshorneC.DivisorLegendre

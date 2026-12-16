module

public import HartshorneC.IncidenceLegendreDifferentialReduction
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Division by p on the special fibre, with compatibility on all affine opens. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace HartshorneC.IncidenceLegendre

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

local notation "W₂" => TruncatedWittVector p 2 k
local notation "red" => OddLegendre.wittReduction p k

variable (param : TruncatedWittVector p 2 k)

local notation "X" => AlgebraicGeometry.ModuliEllipticCurves.PointedFamily.total (family param)
local notation "X₀" => AlgebraicGeometry.ModuliEllipticCurves.PointedFamily.total (family (red param))
local notation "f" => AlgebraicGeometry.ModuliEllipticCurves.PointedFamily.map (family param)
local notation "f₀" => AlgebraicGeometry.ModuliEllipticCurves.PointedFamily.map (family (red param))
local notation "i" => mapFamily red param
local notation "Ω" => Scheme.Hom.relativeDifferentials
local notation "reduce" => reduceDifferential p k param

/-- Restriction of relative differentials to a smaller open. -/
abbrev restrictDifferential {Y S : Scheme.{u}} (q : Y ⟶ S) {U V : Y.Opens} (h : U ≤ V) :
    Γ(Ω q, V) →+ Γ(Ω q, U) := ((Ω q).presheaf.map (homOfLE h).op).hom

private theorem restrictDifferential_comp {Y S : Scheme.{u}} (q : Y ⟶ S)
    {U V W : Y.Opens} (h₁ : U ≤ V) (h₂ : V ≤ W) (ω : Γ(Ω q, W)) :
    restrictDifferential q h₁ (restrictDifferential q h₂ ω) =
      restrictDifferential q (h₁.trans h₂) ω := by
  change (Ω q).presheaf.map _ ((Ω q).presheaf.map _ _) = (Ω q).presheaf.map _ _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem exists_affine_divide_witt (ω : Γ(Ω f, ⊤)) (hω : reduce (⊤ : (X).Opens) ω = 0)
    (U : (X).Opens) (hU : IsAffineOpen U) :
    ∃ q : Γ(Ω f, U), p • q = restrictDifferential f le_top ω := by
  apply ((affine_reduceDifferential_exact p k param U hU).2 _).mp
  rw [← reduceDifferential_restrict p k param (le_top : U ≤ ⊤), hω, map_zero]

omit [PerfectRing k p] in
theorem nsmul_specialDifferential_eq_zero (V : (X₀).Opens) (η : Γ(Ω f₀, V)) : p • η = 0 := by
  have hc := Stacks.Frobenius.cast_eq_zero_of_isInCharacteristic
    (Stacks.Frobenius.isInCharacteristic_of_over (p := p) (Over.mk f₀)) V
  rw [← Nat.cast_smul_eq_nsmul Γ(X₀, V), hc, zero_smul]

/-- Two local divisions of the same relative differential have the same
special-fibre reduction. -/
theorem affine_reduceDifferential_eq_of_nsmul_eq [Smooth f] (U : (X).Opens)
    (hU : IsAffineOpen U) {η η' : Γ(Ω f, U)} (hη : p • η = p • η') :
    reduce U η = reduce U η' := by
  have hsub : p • (η - η') = 0 := by rw [nsmul_sub, hη, sub_self]
  obtain ⟨γ, hγ⟩ := exists_nsmul_affine_differential_of_nsmul_eq_zero p k param U hU hsub
  apply sub_eq_zero.mp
  rw [← map_sub, ← hγ, map_nsmul, nsmul_specialDifferential_eq_zero]

/-- A global differential whose reduction is zero determines a unique global
relative differential on the special fibre. On each affine open the latter
is the reduction of any local quotient by p. -/
theorem existsUnique_divide_reduced_witt [Smooth f] [IsSeparated f]
    (ω : Γ(Ω f, ⊤)) (hω : reduce (⊤ : (X).Opens) ω = 0) :
    ∃! η : Γ(Ω f₀, ⊤), ∀ (U : (X).Opens) (_ : IsAffineOpen U) (q : Γ(Ω f, U)),
      p • q = restrictDifferential f le_top ω →
      restrictDifferential f₀ le_top η = reduce U q := by
  let : (X).IsSeparated := ⟨by
    rw [← terminal.comp_from f]
    infer_instance⟩
  let W : (X).affineOpens → (X₀).Opens := fun U => i ⁻¹ᵁ U.val
  have hdiv (U : (X).affineOpens) : ∃ q : Γ(Ω f, U.val), p • q = restrictDifferential f le_top ω := by
    exact exists_affine_divide_witt p k param ω hω U.val U.property
  let q (U : (X).affineOpens) := (hdiv U).choose
  have hq (U : (X).affineOpens) : p • q U = restrictDifferential f le_top ω := (hdiv U).choose_spec
  let F : TopCat.Sheaf AddCommGrpCat.{u} (X₀).carrier :=
    (SheafOfModules.toSheaf (X₀).ringCatSheaf).obj (Ω f₀)
  let s (U : (X).affineOpens) : Γ(Ω f₀, W U) := reduce U.val (q U)
  have hc : ⊤ ≤ iSup W := ((i).iSup_preimage_eq_top (iSup_affineOpens_eq_top X)).ge
  have hcompat : TopCat.Presheaf.IsCompatible F.obj W s := by
    intro U V
    let T : (X).Opens := U.val ⊓ V.val
    let l : T ≤ U.val := inf_le_left
    let r : T ≤ V.val := inf_le_right
    have hT : IsAffineOpen T := U.property.inf V.property
    change restrictDifferential f₀ ((i).preimage_mono l) (reduce U.val (q U)) =
      restrictDifferential f₀ ((i).preimage_mono r) (reduce V.val (q V))
    rw [reduceDifferential_restrict p k param l, reduceDifferential_restrict p k param r]
    apply affine_reduceDifferential_eq_of_nsmul_eq p k param T hT
    rw [← map_nsmul, ← map_nsmul, hq U, hq V,
      restrictDifferential_comp f l le_top, restrictDifferential_comp f r le_top]
  obtain ⟨η, hη, huniq⟩ := F.existsUnique_gluing' W ⊤ (fun _ => homOfLE le_top) hc s hcompat
  refine ⟨η, ?_, ?_⟩
  · intro U hU t ht
    let V : (X).affineOpens := ⟨U, hU⟩
    refine (hη V).trans ?_
    exact affine_reduceDifferential_eq_of_nsmul_eq p k param U hU ((hq V).trans ht.symm)
  · intro η' hη'
    apply huniq η'
    intro U
    exact hη' U.val U.property (q U) (hq U)

theorem existsUnique_divide_global_witt [Smooth f] [IsSeparated f]
    (ω : Γ(Ω f, ⊤)) (hω : reduceGlobalDifferential p k param ω = 0) :
    ∃! η : Γ(Ω f₀, ⊤), ∀ (U : (X).Opens) (_ : IsAffineOpen U) (q : Γ(Ω f, U)),
      p • q = restrictDifferential f le_top ω →
      restrictDifferential f₀ le_top η = reduce U q :=
  existsUnique_divide_reduced_witt p k param ω
    (reduceDifferential_top_zero_of_global_zero p k param ω hω)

theorem exists_affine_divide_global_witt (ω : Γ(Ω f, ⊤))
    (hω : reduceGlobalDifferential p k param ω = 0) (U : (X).Opens) (hU : IsAffineOpen U) :
    ∃ q : Γ(Ω f, U), p • q = restrictDifferential f le_top ω :=
  exists_affine_divide_witt p k param ω
    (reduceDifferential_top_zero_of_global_zero p k param ω hω) U hU

#print axioms existsUnique_divide_reduced_witt
#print axioms existsUnique_divide_global_witt
#print axioms exists_affine_divide_global_witt

end HartshorneC.IncidenceLegendre

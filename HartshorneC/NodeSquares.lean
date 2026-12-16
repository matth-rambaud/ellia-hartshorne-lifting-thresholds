module

public import HartshorneC.CechBoundary
public import HartshorneC.NodeDetection
public import HartshorneC.DivisorSheafEvaluation

/-! The global node obstruction for two branches, via local detection of Ext. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry Module

namespace HartshorneC.BranchSheaf

open Cech

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
    {A B M W : X.Modules} {a : A ⟶ M} {b : B ⟶ M} [Mono a] [Mono b]
    {ι : Type u} [Fintype ι] (point : ι → X) (frames : ∀ i, FramedNode f a b (point i))
    (q : ∀ i, (stalkFunctor X (point i)).obj W ⟶
      ModuleCat.of (X.presheaf.stalk (point i)) (X.presheaf.stalk (point i)))

section

/-- Duality bounds the dimension of top Ext. Interpolation of coefficient
values and the local Koszul calculation imply that pushouts span it. -/
theorem pushout_surjective
    : letI := baseLinear f
      ∀ [FiniteDimensional k (Ext.{u} (node a b) W 2)]
    (_interpolate : Function.Surjective (pushoutEvaluation point frames q))
    (_hd : finrank k (Ext.{u} (node a b) W 2) ≤ finrank k (ι → k)),
    Function.Surjective ((schemeExtension a b).pushoutLinear k W) := by
  let := baseLinear f
  intro hfin interpolate hd
  exact surjective_of_local_detection (pushoutEvaluation point frames q) _
    interpolate hd (pushout_ne_zero_of_evaluation_ne_zero point frames q)

/-- A section of the node sheaf represented by local branch pairs whose
differences come from a surface cocycle is zero. -/
theorem node_section_zero
    : letI := baseLinear f
      ∀ [FiniteDimensional k (Ext.{u} (node a b) W 2)]
    (_interpolate : Function.Surjective (pushoutEvaluation point frames q))
    (_hd : finrank k (Ext.{u} (node a b) W 2) ≤ finrank k (ι → k))
    (_hdual : ∀ s : X.unitModule ⟶ node a b, s ≠ 0 → ∃ t : Ext.{u} (node a b) W 2,
      (Ext.mk₀ s).comp t (zero_add 2) ≠ 0)
    {J : Type u} (V : J → X.Opens) (_hV : ⊤ ≤ iSup V)
    (c : ∀ i j, (sections (V i ⊓ V j)).obj (schemeExtension a b).B)
    (_hc : Cocycle V (schemeExtension a b).B c)
    (d : ∀ i, (sections (V i)).obj (schemeExtension a b).D)
    (_hdiff : ∀ i j, diff V d i j = (sections _).map
      ((schemeExtension a b).g ≫ (schemeExtension a b).h) (c i j))
    (s : (sections ⊤).obj (node a b))
    (_hs : ∀ i, (res (le_top : V i ≤ ⊤)).app _ s =
      (sections _).map (schemeExtension a b).k (d i)),
    s = 0 := by
  let := baseLinear f
  intro hfin interpolate hd hdual J V hV c hc d hdiff s hs
  apply (Scheme.Modules.unitHomEquivTop _).injective
  refine Eq.trans ?_ (unitHom_zero (node a b)).symm
  exact (schemeExtension a b).zero_of_boundary_zero hdual
    (pushout_surjective point frames q interpolate hd)
    (boundary_zero_of_cocycle V _ hV c hc d hdiff s hs)

end

end HartshorneC.BranchSheaf

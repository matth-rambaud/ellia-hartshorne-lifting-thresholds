module

public import HartshorneC.IncidenceCartierBranchCharts
public import HartshorneC.RatioInduction

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open HartshorneC.Configuration HartshorneC.BranchSheaf HartshorneC.Ratios Stacks.Duality

namespace HartshorneC.LabelledSurface

attribute [local instance] ModuleCat.hasDerivedCategory AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable {p d : ℕ} [NeZero p] {k : Type} [Field k]
    {ι : ZMod p →+* k} {D : Configuration ι} {q : grading k d} (F : LabelledSurface D q)
    {T : Scheme} {J : Type} {g : projectiveHypersurface q ⟶ T}
    {V : J → T.Opens} {r : ℕ} {H : Atlas g V r}

local instance : Mono (twistedBranchInclusion F.doubleUnionTwist F.leftIdeal) :=
  twistedBranchInclusion_mono F.doubleUnionTwist F.leftIdeal F.leftIdeal_cartier

local instance : Mono (twistedBranchInclusion F.doubleUnionTwist F.rightIdeal) :=
  twistedBranchInclusion_mono F.doubleUnionTwist F.rightIdeal F.rightIdeal_cartier

/-- Recover the two marked divisor equations to the required precision.
The branch charts and local node data are those of the actual divisors
on the smooth surface. -/
theorem recover_equations
    (affine : ∀ i, IsAffineOpen (g ⁻¹ᵁ V i))
    (hx : ∀ i, F.leftIdeal.ideal ⟨g ⁻¹ᵁ V i, affine i⟩ = Ideal.span {H.x₀ i})
    (hy : ∀ i, F.rightIdeal.ideal ⟨g ⁻¹ᵁ V i, affine i⟩ = Ideal.span {H.y₀ i})
    (Q : ∀ n : NodeLabel ι,
      (stalkFunctor (projectiveHypersurface q) (F.nodeStalkPoint n)).obj
        (dualizingModule (surfaceMap q)) ⟶
      ModuleCat.of ((projectiveHypersurface q).presheaf.stalk (F.nodeStalkPoint n))
        ((projectiveHypersurface q).presheaf.stalk (F.nodeStalkPoint n)))
    (interpolate : Function.Surjective (pushoutEvaluation
      F.nodeStalkPoint (F.cartierFramedNode F.doubleUnionTwist) Q))
    (hv : Subsingleton (Ext.{0} (projectiveHypersurface q).unitModule F.unionTwist 1))
    (init : Nonempty (Stage H 1)) :
    Nonempty (Stage H (r+1)) := by
  let M := F.doubleUnionTwist
  have : Nonempty (projectiveHypersurface q) := F.surface.nonempty
  have : SmoothOfRelativeDimension 2 (surfaceMap q) := F.surface.smooth
  let : Fintype (NodeLabel ι) := Fintype.ofFinite _
  have : Mono (twistedBranchInclusion M F.leftIdeal) :=
    twistedBranchInclusion_mono M F.leftIdeal F.leftIdeal_cartier
  have : Mono (twistedBranchInclusion M F.rightIdeal) :=
    twistedBranchInclusion_mono M F.rightIdeal F.rightIdeal_cartier
  have : M.IsQuasicoherent := cartierFrame_quasicoherent M
  have : (twistedBranchModule M F.leftIdeal).IsQuasicoherent :=
    twistedBranchModule_quasicoherent M F.leftIdeal F.leftIdeal_cartier
  have : (twistedBranchModule M F.rightIdeal).IsQuasicoherent :=
    twistedBranchModule_quasicoherent M F.rightIdeal F.rightIdeal_cartier
  obtain ⟨P⟩ := init
  exact Ratios.recover_equations (surfaceMap q) F.nodeStalkPoint (F.cartierFramedNode M)
    (F.cartierBranch_stalk_isIso_off_nodes M) Q interpolate
    (P.poleFrameUnion Nat.one_pos F.leftIdeal F.rightIdeal affine hx hy)
    (P.poleFrameOfProduct Nat.one_pos F.leftIdeal F.rightIdeal 2 affine hx hy)
    (F.branchCharts P Nat.one_pos affine hx hy) hv ⟨P⟩

end HartshorneC.LabelledSurface

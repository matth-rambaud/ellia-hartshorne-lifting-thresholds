module

public import HartshorneC.OddSplitCartier
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.PrincipalOfInvertible

/-!
# Affine charts for a special effective Cartier divisor

Over a surjective closed reduction, every point of the lift has an
affine neighbourhood on whose special fibre the given divisor is
principal. Shrink on the special fibre and lift the function defining
the basic open to the ambient affine ring.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Divisors

namespace HartshorneC.OddSplit

universe u

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- A special effective Cartier divisor admits local equations on the
reductions of affine neighbourhoods of every point of the lift. -/
theorem exists_affineChart_special_equation {X X₀ : Scheme.{u}} (r : X₀ ⟶ X)
    [IsClosedImmersion r] (hr : Function.Surjective r) (D : X₀.IdealSheafData)
    (hD : IsEffectiveCartierDivisor D) (x : X) :
    ∃ (U : X.affineOpens) (f : Γ(X₀, r ⁻¹ᵁ U.val)),
      x ∈ U.val ∧ D.ideal (reductionOpen r U) = Ideal.span {f} := by
  obtain ⟨x₀, rfl⟩ := hr x
  obtain ⟨U, hU, hxU, -⟩ := (Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
    (TopologicalSpace.Opens.mem_top (r x₀))
  let U₀ := reductionOpen r ⟨U, hU⟩
  obtain ⟨V, f, hxV, hV, -⟩ := exists_affineOpens_ideal_eq_span_of_isEffectiveCartierDivisor D hD x₀
  obtain ⟨g, g', e, hxg⟩ := exists_basicOpen_le_affine_inter U₀.property V.property x₀ ⟨hxU, hxV⟩
  obtain ⟨G, hG⟩ := r.app_surjective U hU g
  let W : X.affineOpens := ⟨X.basicOpen G, hU.basicOpen G⟩
  have hW : r ⁻¹ᵁ W.val = X₀.basicOpen g := by
    change r ⁻¹ᵁ X.basicOpen G = X₀.basicOpen g
    rw [r.preimage_basicOpen, hG]
  have hxW : r x₀ ∈ W.val := by
    change x₀ ∈ r ⁻¹ᵁ W.val
    rwa [hW]
  have hWV : r ⁻¹ᵁ W.val ≤ V.val := hW.le.trans (e.le.trans (X₀.basicOpen_le g'))
  refine ⟨W, (X₀.presheaf.map (homOfLE hWV).op).hom f, hxW, ?_⟩
  rw [← D.map_ideal (U := reductionOpen r W) (V := V) hWV, hV,
    Ideal.map_span, Set.image_singleton]
  rfl

#print axioms exists_affineChart_special_equation

end HartshorneC.OddSplit

module

public import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.Tangent.Unramified

/-!
# Closed immersion criteria for a proper scheme over an algebraically closed field
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HartshorneC.OddSplit

universe u

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [IsAlgClosed k] {C Y : Scheme.{u}}

/-- A proper formally unramified morphism from a scheme locally of finite
type over an algebraically closed field is a closed immersion if it is
injective on closed points. -/
theorem isClosedImmersion_of_proper_of_injOn_closedPoints
    (j : C ⟶ Y) (q : Y ⟶ Spec (.of k)) [IsProper j] [LocallyOfFiniteType (j ≫ q)]
    [FormallyUnramified j] (hj : Set.InjOn j (closedPoints C)) :
    IsClosedImmersion j := by
  refine isClosedImmersion_of_isProper_of_formallyUnramified j q ?_
  intro a b ha hb hab
  let e := pointEquivClosedPoint (j ≫ q)
  have he : e ⟨a, ha⟩ = e ⟨b, hb⟩ := by
    apply Subtype.ext
    apply hj (e ⟨a, ha⟩).property (e ⟨b, hb⟩).property
    exact congrArg (fun g : Spec (.of k) ⟶ Y => g (IsLocalRing.closedPoint k)) hab
  exact congrArg Subtype.val (e.injective he)

/-- A formally unramified morphism from a proper scheme to a separated
scheme over an algebraically closed field is a closed immersion if it is
injective on the closed points of its source. -/
theorem isClosedImmersion_of_injOn_closedPoints
    (j : C ⟶ Y) (p : C ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k))
    (h : j ≫ q = p) [IsProper p] [IsSeparated q] [FormallyUnramified j]
    (hj : Set.InjOn j (closedPoints C)) : IsClosedImmersion j := by
  subst p
  have : IsProper j := IsProper.of_comp j q
  exact isClosedImmersion_of_proper_of_injOn_closedPoints j q hj

/-- Injectivity on closed points and injectivity of the relative tangent maps
at those points suffice for a morphism from a proper scheme to a separated
scheme over an algebraically closed field to be a closed immersion. -/
theorem isClosedImmersion_of_injOn_closedPoints_of_tangentMap_injective
    (j : C ⟶ Y) (p : C ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k))
    (h : j ≫ q = p) [IsProper p] [IsSeparated q] (hj : Set.InjOn j (closedPoints C))
    (ht : ∀ (x : C), IsClosed ({x} : Set C) → ∀ [IsIso (j.residueFieldMap x)],
      Function.Injective (AlgebraicGeometry.tangentMap j p q h x)) :
    IsClosedImmersion j := by
  subst p
  have : JacobsonSpace C := LocallyOfFiniteType.jacobsonSpace (j ≫ q)
  have : FormallyUnramified j := formallyUnramified_of_unramifiedAt_closedPoints j fun x hx => by
    have : IsIso (j.residueFieldMap x) := isIso_residueFieldMap_of_isClosed j q x hx
    exact (injective_tangentMap_iff_unramifiedAt_of_locallyOfFiniteType_base
      j (j ≫ q) q x rfl).mp (ht x hx)
  exact isClosedImmersion_of_injOn_closedPoints j (j ≫ q) q rfl hj

#print axioms isClosedImmersion_of_injOn_closedPoints
#print axioms isClosedImmersion_of_injOn_closedPoints_of_tangentMap_injective

end HartshorneC.OddSplit

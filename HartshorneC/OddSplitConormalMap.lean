module

public import HartshorneC.OddSplitConormal
public import StacksFrontier.AlgebraicGeometry.Thickenings.UniversalConormalGenerators

/-!
# Conormal reduction as a morphism on the ambient scheme

The conormal morphism of a square of closed immersions, transposed to
the ambient scheme, sends classes of equations to classes of their
pullbacks. For the special fibre this is reduction of conormal classes.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open RingedSpaceModuleAdjunction

namespace HartshorneC.OddSplit

universe u

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

section ConormalSquare

variable {C X C' X' : Scheme.{u}} (i : C ⟶ X) (j : C' ⟶ X')
  [IsClosedImmersion i] [IsClosedImmersion j]
  (f : C ⟶ C') (g : X ⟶ X') (comm : i ≫ g = f ≫ j)

/-- The transpose of the conormal morphism of a commutative square of
closed immersions, written on the ambient scheme. -/
def ambientConormalSquareMap : ambientConormal j ⟶
    (Scheme.Modules.pushforward g).obj (ambientConormal i) := by
  let iR := i.toLRSHom.toShHom
  let jR := j.toLRSHom.toShHom
  let fR := f.toLRSHom.toShHom
  let gR := g.toLRSHom.toShHom
  have c : iR ≫ gR = fR ≫ jR := Stacks.Immersion.toShHom_square comm
  let N := Stacks.ClosedImmersion.conormalSheaf iR
  let M := Stacks.ClosedImmersion.conormalSheaf jR
  let p : (modulePullback fR).obj M ⟶ N :=
    Stacks.ClosedImmersion.conormalSheafMap (i := iR) (j := jR) (f := fR) (k := gR) c
  let p' : M ⟶ (modulePushforward fR).obj N :=
    (modulePullbackPushforwardAdjunction fR).homEquiv M N p
  change (modulePushforward jR).obj M ⟶ (modulePushforward gR).obj ((modulePushforward iR).obj N)
  exact (modulePushforward jR).map p' ≫ (modulePushforwardSquareIso fR gR iR jR c).inv.app N

/-- The pullback of a section of the defining ideal in a commutative
square of closed immersions. -/
def idealSquarePullback :
    Stacks.ClosedImmersion.idealSheaf j.toLRSHom.toShHom ⟶
      (Scheme.Modules.pushforward g).obj (Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom) :=
  (modulePullbackPushforwardAdjunction g.toLRSHom.toShHom).unit.app _ ≫
    (modulePushforward g.toLRSHom.toShHom).map
      (Stacks.ClosedImmersion.idealSheafMap (Stacks.Immersion.toShHom_square comm))

omit [IsClosedImmersion i] in
/-- The quotient to the conormal commutes with the pullback of defining
equations in the commutative square. -/
theorem ambientConormalSquareMap_quotient :
    closedConormalQuotient j ≫ ambientConormalSquareMap i j f g comm =
      (Scheme.IdealSheafData.kerUnitSubmoduleIsoIdealSheaf j).hom ≫
        idealSquarePullback i j f g comm ≫ (Scheme.Modules.pushforward g).map
          ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
            (Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom)) := by
  let iR := i.toLRSHom.toShHom
  let jR := j.toLRSHom.toShHom
  let fR := f.toLRSHom.toShHom
  let gR := g.toLRSHom.toShHom
  let c := Stacks.Immersion.toShHom_square comm
  let J := Stacks.ClosedImmersion.idealSheaf jR
  let I := Stacks.ClosedImmersion.idealSheaf iR
  let N := Stacks.ClosedImmersion.conormalSheaf iR
  let p := (modulePullbackPushforwardAdjunction fR).homEquiv
    (Stacks.ClosedImmersion.conormalSheaf jR) N (Stacks.ClosedImmersion.conormalSheafMap c)
  let s := (modulePushforwardSquareIso fR gR iR jR c).app N
  let e := (Scheme.IdealSheafData.kerUnitSubmoduleIsoIdealSheaf j).hom
  change (e ≫ (modulePullbackPushforwardAdjunction jR).unit.app J) ≫
      (modulePushforward jR).map p ≫ s.inv =
    e ≫ ((modulePullbackPushforwardAdjunction gR).unit.app J ≫
      (modulePushforward gR).map (Stacks.ClosedImmersion.idealSheafMap c)) ≫
        (modulePushforward gR).map ((modulePullbackPushforwardAdjunction iR).unit.app I)
  have h := Stacks.ClosedImmersion.unit_comp_pushforward_homEquiv_conormalSheafMap c
  change (modulePullbackPushforwardAdjunction jR).unit.app J ≫ (modulePushforward jR).map p =
    ((modulePullbackPushforwardAdjunction gR).unit.app J ≫
      (modulePushforward gR).map (Stacks.ClosedImmersion.idealSheafMap c) ≫
        (modulePushforward gR).map ((modulePullbackPushforwardAdjunction iR).unit.app I)) ≫ s.hom at h
  rw [Category.assoc, ← Category.assoc ((modulePullbackPushforwardAdjunction jR).unit.app J),
    h, Category.assoc _ s.hom s.inv, s.hom_inv_id, Category.comp_id, Category.assoc]

/-- On affine opens a conormal class is pulled back by applying the
ambient ring homomorphism to a representative equation. -/
theorem ambientConormalSquareMap_toCotangent (U : X'.affineOpens)
    (hV : IsAffineOpen (g ⁻¹ᵁ U.val)) (x : j.ker.ideal U)
    (y : i.ker.ideal ⟨g ⁻¹ᵁ U.val, hV⟩) (hy : (y : Γ(X, g ⁻¹ᵁ U.val)) = g.app U.val x) :
    ambientConormalEquiv i ⟨g ⁻¹ᵁ U.val, hV⟩
      ((ambientConormalSquareMap i j f g comm).app U.val
        (Scheme.Modules.Hom.app (closedConormalQuotient j) U.val (idealSection j.ker U x))) =
      (i.ker.ideal ⟨g ⁻¹ᵁ U.val, hV⟩).toCotangent y := by
  let V : X.affineOpens := ⟨g ⁻¹ᵁ U.val, hV⟩
  let ej := Scheme.IdealSheafData.kerUnitSubmoduleIsoIdealSheaf j
  let ei := Scheme.IdealSheafData.kerUnitSubmoduleIsoIdealSheaf i
  let xj := ej.hom.val.app (op U.val) (idealSection j.ker U x)
  let yi := (idealSquarePullback i j f g comm).val.app (op U.val) xj
  have hyi : yi = ei.hom.val.app (op V.val) (idealSection i.ker V y) := by
    apply (CategoryTheory.Iso.toLinearEquiv (R := Γ(X, V.val))
      (Stacks.Conormal.idealSheafSectionsIso i V.val)).injective
    apply Subtype.ext
    change (↑((Stacks.Conormal.idealSheafSectionsIso i V.val).hom.hom yi) : Γ(X, V.val)) =
      ↑((Stacks.Conormal.idealSheafSectionsIso i V.val).hom.hom
        (ei.hom.val.app (op V.val) (idealSection i.ker V y)))
    have h := Stacks.ClosedImmersion.unit_comp_pushforward_idealSheafMap_comp_ι
      (Stacks.Immersion.toShHom_square comm)
    have h' := congrArg (fun m => m.val.app (op U.val) xj) h
    have hi := congrArg (fun m => m.val.app (op V.val) (idealSection i.ker V y))
      (Scheme.IdealSheafData.kerUnitSubmoduleIsoIdealSheaf_hom_comp_idealSheafι i)
    have hj := congrArg (fun m => m.val.app (op U.val) (idealSection j.ker U x))
      (Scheme.IdealSheafData.kerUnitSubmoduleIsoIdealSheaf_hom_comp_idealSheafι j)
    change (Stacks.ClosedImmersion.idealSheafι i.toLRSHom.toShHom).val.app (op V.val) yi = _
    change (Stacks.ClosedImmersion.idealSheafι i.toLRSHom.toShHom).val.app (op V.val)
      (ei.hom.val.app (op V.val) (idealSection i.ker V y)) = (y : Γ(X, V.val)) at hi
    change (Stacks.ClosedImmersion.idealSheafι j.toLRSHom.toShHom).val.app (op U.val) xj =
      (x : Γ(X', U.val)) at hj
    change (Stacks.ClosedImmersion.idealSheafι i.toLRSHom.toShHom).val.app (op V.val) yi =
      (g.app U.val).hom ((Stacks.ClosedImmersion.idealSheafι j.toLRSHom.toShHom).val.app
        (op U.val) xj) at h'
    exact h'.trans ((congrArg (g.app U.val).hom hj).trans (hy.symm.trans hi.symm))
  have h := congrArg (fun m => m.val.app (op U.val) (idealSection j.ker U x))
    (ambientConormalSquareMap_quotient i j f g comm)
  change _ = ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
    (Stacks.ClosedImmersion.idealSheaf i.toLRSHom.toShHom)).val.app (op V.val) yi at h
  change ambientConormalEquiv i V ((closedConormalQuotient j ≫ ambientConormalSquareMap i j f g comm).val.app
    (op U.val) (idealSection j.ker U x)) = _
  rw [h, hyi]
  exact ambientConormalEquiv_quotient i V y

end ConormalSquare

#print axioms ambientConormalSquareMap_quotient
#print axioms ambientConormalSquareMap_toCotangent

end HartshorneC.OddSplit

module
public import HartshorneC.OddRamificationCut
public import StacksFrontier.RingTheory.KaehlerDifferentialIso
public import StacksFrontier.AlgebraicGeometry.Modules.InvertibleStalkFree
public import StacksFrontier.AlgebraicGeometry.F6Rank136.SmoothIsNodal

/-! Testing simple ramification on an open chart. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Hom IsLocalRing
open Stacks.ModuleStalk Stacks.RelativeDifferentialStalkMap Stacks.Ample
open scoped Stacks.ModuleStalk
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {X Y U S : Scheme.{0}}

def SimpleAt (F : X ⟶ Y) (x : X) : Prop :=
  letI : Algebra (Y.presheaf.stalk (F x)) (X.presheaf.stalk x) := (F.stalkMap x).hom.toAlgebra
  maximalIdeal (X.presheaf.stalk x) ≤ Module.annihilator (X.presheaf.stalk x)
    Ω[X.presheaf.stalk x⁄Y.presheaf.stalk (F x)]

open Stacks.KaehlerDifferentialSquare in
theorem simpleAt_of_open (j : U ⟶ X) [IsOpenImmersion j] (F : X ⟶ Y) (u : U)
    (h : SimpleAt (j ≫ F) u) : SimpleAt F (j u) := by
  let R := Y.presheaf.stalk (F (j u))
  let A := X.presheaf.stalk (j u)
  let B := U.presheaf.stalk u
  let : Algebra R A := (F.stalkMap (j u)).hom.toAlgebra
  let : Algebra R B := ((j ≫ F).stalkMap u).hom.toAlgebra
  let σ : A →+* B := (j.stalkMap u).hom
  have he (r : R) : σ (algebraMap R A r) = algebraMap R B (RingHom.id R r) := by
    change σ _ = ((j ≫ F).stalkMap u).hom r
    rw [Scheme.Hom.stalkMap_comp]; rfl
  have : IsIso (j.stalkMap u) := (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion j)).2 u
  have hb : Function.Bijective σ := ConcreteCategory.bijective_of_isIso (j.stalkMap u)
  let T := Stacks.KaehlerDifferentialSquare.map he
  have ht : Function.Bijective T :=
    bijective_of_map_D he Function.bijective_id hb (map_add T) (map_smulₛₗ T) (map_D he)
  intro a ha
  have hσ : a ∈ (maximalIdeal B).comap σ := by rwa [maximalIdeal_comap]
  refine Module.mem_annihilator.mpr fun w => ht.injective ?_
  rw [map_smulₛₗ, map_zero]
  exact Module.mem_annihilator.mp (h hσ) _

theorem simpleAt_of_derivative_cut (F : X ⟶ Y) (g : X ⟶ S)
    [IsInvertibleModule X (relativeDifferentials g)]
    (a b : Γ(X,⊤)) (I : X.IdealSheafData)
    (hI : I = AlgebraicGeometry.zeroScheme X (relativeDifferentials g)
      ((universalRelativeDerivation g).d a) ⊔ AlgebraicGeometry.zeroScheme X
        (relativeDifferentials g) ((universalRelativeDerivation g).d b))
    [IsReduced I.subscheme] (hclosed : ∀ x ∈ I.support, IsClosed ({x} : Set X))
    (x : X) (ρ : S.presheaf.stalk (g x) →+* Y.presheaf.stalk (F x))
    (hρ : (F.stalkMap x).hom.comp ρ = (g.stalkMap x).hom)
    (ha : (X.presheaf.Γgerm x).hom a ∈ Set.range (F.stalkMap x).hom)
    (hb : (X.presheaf.Γgerm x).hom b ∈ Set.range (F.stalkMap x).hom) :
    SimpleAt F x := by
  classical
  let R := S.presheaf.stalk (g x)
  let A := Y.presheaf.stalk (F x)
  let B := X.presheaf.stalk x
  let : Algebra R A := ρ.toAlgebra
  let : Algebra A B := (F.stalkMap x).hom.toAlgebra
  let : Algebra R B := (g.stalkMap x).hom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' hρ.symm
  let L := relativeDifferentials g
  obtain ⟨V,hV,c,hc⟩ := Stacks.InvertibleStalk.exists_germ_isStalkBasis (relativeDifferentials g) x
  let E : L.presheaf.stalk x ≃ₗ[B] Ω[B⁄R] := relativeDifferentialsStalkKaehlerEquiv g x
  let e : Ω[B⁄R] ≃ₗ[B] B := E.symm.trans hc.coord
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  have hm := maximal_le_derivative_span g a b I hI hclosed x e
  rw [← hu, ← hv] at hm
  exact hm.trans (annihilator_of_fibre_derivatives R A B e u v)

#print axioms simpleAt_of_derivative_cut
#print axioms simpleAt_of_open
end HartshorneC.OddSplit

module

public import HartshorneC.DivisorOddDerivativeJet
public import HartshorneC.IncidenceOddProjectionDerivative
public import HartshorneC.FullPrimeCurveDifferentialCoordinates

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom CategoryTheory TopologicalSpace Opposite
open Stacks.Divisors Stacks.Bertini Stacks.ImmersionEvaluationSurjective
open Stacks.RelativeDifferentialStalkMap IsLocalRing
open scoped Stacks.ModuleStalk

namespace HartshorneC

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

/-- At a closed point of a scheme locally of finite type over an algebraically
closed field, the residue map is already surjective on the image of the
intermediate base stalk. -/
theorem surjective_base_stalk_to_residue_of_isClosed
    {k : Type} [Field k] [IsAlgClosed k] {X S : Scheme}
    (g : X ⟶ S) (p : S ⟶ Spec (.of k)) [LocallyOfFiniteType (g ≫ p)]
    (x : X) (hx : IsClosed ({x} : Set X)) :
    Function.Surjective fun r : S.presheaf.stalk (g x) =>
      residue (X.presheaf.stalk x) ((g.stalkMap x).hom r) := by
  let : Algebra k (X.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (g ≫ p).appTop ≫ X.Γevaluation x).hom.toAlgebra
  intro b
  obtain ⟨c, hc⟩ := (bijective_algebraMap_residueField_of_isClosed (g ≫ p) x hx).2 b
  let w := p.appTop ((Scheme.ΓSpecIso (.of k)).inv c)
  refine ⟨S.presheaf.germ ⊤ (g x) trivial w, ?_⟩
  change X.residue x (g.stalkMap x (S.presheaf.germ ⊤ (g x) trivial w)) = b
  have hg := congrArg (X.residue x).hom (Scheme.Hom.germ_stalkMap_apply g ⊤ x trivial w)
  rw [hg]
  change X.Γevaluation x (g.appTop (p.appTop ((Scheme.ΓSpecIso (.of k)).inv c))) = b
  have hp : (g ≫ p).appTop ((Scheme.ΓSpecIso (.of k)).inv c) =
      g.appTop (p.appTop ((Scheme.ΓSpecIso (.of k)).inv c)) := by
    rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
  rw [← hp]
  exact hc

/-- A function system that separates second jets at a closed point yields
first-jet surjectivity of its relative derivatives, in relative dimension
one and odd characteristic. -/
theorem surjective_evalVector_relativeDerivativeFamily_of_second_jets
    {k : Type} [Field k] [IsAlgClosed k] {X S : Scheme}
    (g : X ⟶ S) [SmoothOfRelativeDimension 1 g]
    (p : S ⟶ Spec (.of k)) [LocallyOfFiniteType (g ≫ p)]
    {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ψ : V →ₗ[k] globalSections k (g ≫ p) X.unitModule)
    (h2 : IsUnit (2 : k)) (x : X) (hx : IsClosed ({x} : Set X))
    (hjet : ∀ a : X.presheaf.stalk x, ∃ v : V,
      (X.presheaf.Γgerm x).hom (ψ v) - a ∈ maximalIdeal (X.presheaf.stalk x) ^ 3) :
    Function.Surjective ((relativeDerivativeFamily g p ψ).evalVector x) := by
  classical
  let D := relativeDerivativeFamily g p ψ
  let A := X.presheaf.stalk x
  let R := S.presheaf.stalk (g x)
  let : Algebra R A := (g.stalkMap x).hom.toAlgebra
  let : Stacks.Ample.IsInvertibleModule X (relativeDifferentials g) := D.isInvertible
  obtain ⟨U,hU,v,hv⟩ := Stacks.InvertibleStalk.exists_germ_isStalkBasis (relativeDifferentials g) x
  let E : (relativeDifferentials g).presheaf.stalk x ≃ₗ[A] Ω[A⁄R] :=
    relativeDifferentialsStalkKaehlerEquiv g x
  let T : Ω[A⁄R] ≃ₗ[A] A := E.symm.trans hv.coord
  let d : Derivation R A A := T.toLinearMap.compDer (KaehlerDifferential.D R A)
  obtain ⟨u, hu, hu'⟩ := exists_parameter_with_unit_derivative T
    (surjective_base_stalk_to_residue_of_isClosed g p x hx)
  have h2A : IsUnit (2 : A) := by
    simpa only [map_ofNat] using h2.map (baseGerm (g ≫ p) x)
  have hcomp (v : V) :
      hv.coord (((relativeDifferentials g).presheaf.Γgerm x).hom (D.sectionOf v)) =
        d ((X.presheaf.Γgerm x).hom (ψ v)) := by
    have hg : E (((relativeDifferentials g).presheaf.Γgerm x).hom
        ((universalRelativeDerivation g).d (X := op ⊤) (ψ v))) =
        KaehlerDifferential.D R A ((X.presheaf.Γgerm x).hom (ψ v)) :=
      relativeDifferentialsStalkKaehlerEquiv_germ_d g x
        (OrderDual.toDual (⟨⊤, trivial⟩ : OpenNhds x)) (ψ v)
    change hv.coord (((relativeDifferentials g).presheaf.Γgerm x).hom
      ((universalRelativeDerivation g).d (X := op ⊤) (ψ v))) =
      hv.coord (E.symm (KaehlerDifferential.D R A ((X.presheaf.Γgerm x).hom (ψ v))))
    rw [← hg, E.symm_apply_apply]
  intro q
  change evalQuotient (g ≫ p) (relativeDifferentials g) x at q
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨a, ha⟩ := exists_derivative_congruent_mod_ideal_sq d (maximalIdeal A) h2A u hu hu'
    (hv.coord w)
  obtain ⟨v, hV⟩ := hjet a
  have he : d ((X.presheaf.Γgerm x).hom (ψ v)) - d a ∈ maximalIdeal A ^ 2 := by
    rw [← map_sub]
    exact derivation_mem_ideal_sq_of_mem_cube d (maximalIdeal A) hV
  refine ⟨v, (Submodule.Quotient.eq _).mpr ?_⟩
  apply (mem_maximalSqSmul_iff_coord (relativeDifferentials g) hv).mpr
  change hv.coord (((relativeDifferentials g).presheaf.Γgerm x).hom (D.sectionOf v) - w) ∈
    maximalIdeal A ^ 2
  rw [map_sub, hcomp v]
  have hsum := Ideal.add_mem (maximalIdeal A ^ 2) he ha
  rw [sub_add_sub_cancel] at hsum
  exact hsum

#print axioms surjective_base_stalk_to_residue_of_isClosed
#print axioms surjective_evalVector_relativeDerivativeFamily_of_second_jets

end HartshorneC

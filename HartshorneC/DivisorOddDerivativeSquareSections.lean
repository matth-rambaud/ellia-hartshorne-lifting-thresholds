module

public import HartshorneC.DivisorOddDerivativeSecondJet
public import HartshorneC.DivisorOddBertiniJets
public import HartshorneC.IncidenceOddProjectionDerivative
public import StacksFrontier.AlgebraicGeometry.Modules.InvertibleStalkCoordinate

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace IsLocalRing
open Stacks.Ample Stacks.Divisors Stacks.Bertini Stacks.ImmersionEvaluationSurjective
open Stacks.InvertibleStalk
open scoped Stacks.ModuleStalk

namespace HartshorneC

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

/-- The stalk coordinate of a global section, regarded as an additive map. -/
def stalkCoordAdd {X : Scheme} (M : X.Modules) [IsInvertibleModule X M]
    {x : X} {s : Γ(M, ⊤)} (hs : x ∈ nonvanishingLocus M s) :
    Γ(M, ⊤) →+ X.presheaf.stalk x where
  toFun := stalkCoord M hs
  map_zero' := stalkCoord_zero hs
  map_add' := stalkCoord_add hs

/-- The square of a line bundle carrying an immersive family separates
second jets at closed points. Tensor products of the coordinate sections
supply the quadratic terms. -/
theorem exists_complete_second_jets_tensor_square
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (M : X.Modules) [IsInvertibleModule X M]
    (hM : Stacks.VeryAmpleFixedTwist.FamilyImmersion f M)
    (x : X) (hx : IsClosed ({x} : Set X)) (base : Γ(M, ⊤))
    (hbase : x ∈ nonvanishingLocus M base) :
    let N := Scheme.Modules.tensorObj M M
    letI : IsInvertibleModule X N := Stacks.AmplePullbackPart1.isInvertibleModule_tensorModules X M M
    ∀ a : X.presheaf.stalk x, ∃ s : Γ(N, ⊤),
      stalkCoord N (mem_nonvanishingLocus_tensorSectionsAt hbase hbase) s - a ∈
        maximalIdeal (X.presheaf.stalk x) ^ 3 := by
  dsimp only
  let A := X.presheaf.stalk x
  let N := Scheme.Modules.tensorObj M M
  let hbase₂ := mem_nonvanishingLocus_tensorSectionsAt hbase hbase
  let P := (stalkCoordAdd M hbase).range
  let Q := (stalkCoordAdd N hbase₂).range
  have h1 : (1 : A) ∈ P := ⟨base, stalkCoord_self hbase⟩
  have hprod : ∀ a ∈ P, ∀ b ∈ P, a * b ∈ Q := by
    rintro a ⟨s,rfl⟩ b ⟨t,rfl⟩
    exact ⟨_, stalkCoord_tensorSectionsAt hbase hbase s t⟩
  obtain ⟨m, s, hs⟩ := exists_surjective_evalCoord_of_familyImmersion f M hM
  let D := curveFamily f s
  have hsurj : Function.Surjective (D.evalVector x) := by
    apply surjective_evalVector_of_sections D (fun i => Pi.single i 1)
    have h : (fun i => D.sectionOf (Pi.single i 1)) = s :=
      funext (curveFamily_section_single f s)
    simpa only [h] using hs x hx
  let b := (M.presheaf.Γgerm x).hom base
  have hb : IsStalkBasis M x b :=
    Stacks.EnriquesSeveriZariski.isStalkBasis_Γgerm_of_mem_nonvanishingLocus M base hbase
  have hp : ∀ a : A, ∃ r ∈ P, r - a ∈ maximalIdeal A ^ 2 := by
    intro a
    obtain ⟨v,hv⟩ := hsurj (evalQuotientMk D.toBase x (a • b))
    refine ⟨stalkCoord M hbase (D.sectionOf v), ⟨D.sectionOf v,rfl⟩, ?_⟩
    have hg : ((M.presheaf.Γgerm x).hom (D.sectionOf v)) - a • b ∈ maximalSqSmul M x :=
      (Submodule.Quotient.eq _).mp hv
    have he := (mem_maximalSqSmul_iff_coord M hb).mp hg
    rw [map_sub, hb.coord_smul] at he
    exact he
  intro a
  obtain ⟨r,⟨sec,rfl⟩,ha⟩ :=
    exists_approx_mod_cube_of_products (maximalIdeal A) P Q h1 hprod hp a
  exact ⟨sec, ha⟩

#print axioms exists_complete_second_jets_tensor_square

end HartshorneC

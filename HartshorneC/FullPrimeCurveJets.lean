module

public import HartshorneC.FullPrimeCurveInterpolation
public import HartshorneC.IncidencePrimeCurveLocalJet
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.FieldTheory.Perfect

/-! Simultaneous values and relative first jets of sections in high twists. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace IsLocalRing
open Stacks.Divisors Stacks.ProjectiveCohomology Stacks.Ample

namespace HartshorneC.Full

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The value and the relative first differential, in the algebra structure
of the morphism on local rings. -/
abbrev RelativeJetTarget {X Y : Scheme} (f : X ⟶ Y) (x : X) : Type :=
  letI : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  PrimeCurveLocalJet.Target (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)

abbrev relativeJet {X Y : Scheme} (f : X ⟶ Y) (x : X) :
    X.presheaf.stalk x →+ RelativeJetTarget f x :=
  letI : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  PrimeCurveLocalJet.jet (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)

private theorem finite_closedPointResidueField {k : Type} [Field k] [Finite k] {X : Scheme}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X) (hx : IsClosed ({x} : Set X)) :
    Finite (X.residueField x) := by
  have : IsClosedImmersion (X.fromSpecResidueField x) := isClosed_singleton_iff_isClosedImmersion.mp hx
  let g := X.fromSpecResidueField x ≫ f
  have : LocallyOfFiniteType g := by unfold g; infer_instance
  let gtop := g.appLE ⊤ ⊤ (by simp)
  have hg : gtop.hom.FiniteType :=
    g.finiteType_appLE (isAffineOpen_top _) (isAffineOpen_top _) (by simp)
  let φ := (Scheme.ΓSpecIso (.of k)).inv ≫ gtop ≫ (Scheme.ΓSpecIso (X.residueField x)).hom
  have hφ : φ.hom.FiniteType := by
    have h₁ := RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (.of k)).inv.hom
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2
    have h₂ := RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (X.residueField x)).hom.hom
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (X.residueField x)).hom).2
    exact (h₂.comp hg).comp h₁
  let : Algebra k (X.residueField x) := φ.hom.toAlgebra
  have : Algebra.FiniteType k (X.residueField x) := hφ
  have : Module.Finite k (X.residueField x) :=
    finite_of_finite_type_of_isJacobsonRing k (X.residueField x)
  exact Module.finite_of_finite k

private def fieldStalkRingEquiv (k : Type) [Field k] (x : Spec (.of k)) :
    k ≃+* (Spec (.of k)).presheaf.stalk x := by
  let B := (Spec.structureSheaf k).presheaf.stalk x
  let : Algebra k B := StructureSheaf.stalkAlgebra k x
  have : x.asIdeal.IsPrime := x.isPrime
  let : IsLocalization.AtPrime B x.asIdeal := StructureSheaf.IsLocalization.to_stalk k x
  let e : k ≃ₐ[k] B := IsLocalization.atUnits k x.asIdeal.primeCompl fun a ha => by
    change a ∉ x.asIdeal at ha
    exact isUnit_iff_ne_zero.mpr (fun h => ha (h ▸ zero_mem _))
  exact e.toRingEquiv

/-- At a closed point of a scheme of finite type over a finite field, the
relative first jet is onto and its kernel is the squared maximal ideal. -/
theorem relativeJet_surjective_and_ker_of_isClosed {k : Type} [Field k] [Finite k] {X : Scheme}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X) (hx : IsClosed ({x} : Set X)) :
    Function.Surjective (relativeJet f x) ∧
      ∀ a : X.presheaf.stalk x, relativeJet f x a = 0 ↔ a ∈ maximalIdeal (X.presheaf.stalk x) ^ 2 := by
  let B := (Spec (.of k)).presheaf.stalk (f x)
  let A := X.presheaf.stalk x
  let : Algebra B A := (f.stalkMap x).hom.toAlgebra
  let : IsLocalHom (algebraMap B A) := show IsLocalHom (f.stalkMap x).hom from inferInstance
  let e := fieldStalkRingEquiv k (f x)
  have hB : IsField B := MulEquiv.isField (Field.toIsField k) e.symm.toMulEquiv
  have hmax : maximalIdeal B = ⊥ := IsLocalRing.isField_iff_maximalIdeal_eq.mp hB
  let : Finite B := Finite.of_equiv k e.toEquiv
  let : Finite (ResidueField B) := Finite.of_surjective (residue B) residue_surjective
  let : Finite (ResidueField A) := finite_closedPointResidueField f x hx
  let : Module.Finite (ResidueField B) (ResidueField A) := Module.Finite.of_finite
  let : Algebra.IsSeparable (ResidueField B) (ResidueField A) := inferInstance
  exact ⟨PrimeCurveLocalJet.jet_surjective B A, PrimeCurveLocalJet.jet_eq_zero_iff B A hmax⟩

/-- Scalar values can be prescribed at every point of a finite closed set. -/
theorem exists_interpolate_values_positiveCartierClass
    {k : Type} [Field k] {d : ℕ} (q : grading k d)
    (M : (projectiveHypersurface q).Modules) [IsInvertibleModule (projectiveHypersurface q) M]
    (T : Finset (projectiveHypersurface q)) (hT : ∀ x ∈ T, IsClosed ({x} : Set (projectiveHypersurface q))) :
    ∃ b : ℕ, ∀ n : ℕ, b ≤ n →
      let S := projectiveHypersurface q
      let L := positiveCartierClass q M n
      ∀ (m : ∀ x : T, L.presheaf.stalk x.val) (hm : ∀ x : T, IsStalkBasis L x.val (m x))
        (c : ∀ x : T, S.residueField x.val),
      ∃ s : Γ(L, ⊤), ∀ x : T,
        S.residue x.val ((hm x).coord ((L.presheaf.Γgerm x.val).hom s)) = c x := by
  obtain ⟨b, hb⟩ := exists_interpolate_stalkCoordinates_positiveCartierClass q M T hT 0
  refine ⟨b, ?_⟩
  intro n hn S L m hm c
  have hsurj (x : T) := (S.residue_surjective x.val) (c x)
  choose v hv using hsurj
  obtain ⟨s, hs⟩ := hb n hn m hm v
  refine ⟨s, fun x => ?_⟩
  have h := hs x
  rw [zero_add, pow_one, ← ker_residue, RingHom.mem_ker, map_sub, sub_eq_zero] at h
  exact h.trans (hv x)

/-- Relative first jets can be prescribed at every point of a finite closed
set, using any choice of stalk bases for the twisted line bundle. -/
theorem exists_interpolate_firstJets_positiveCartierClass
    {k : Type} [Field k] [Finite k] {d : ℕ} (q : grading k d)
    (M : (projectiveHypersurface q).Modules) [IsInvertibleModule (projectiveHypersurface q) M]
    (T : Finset (projectiveHypersurface q)) (hT : ∀ x ∈ T, IsClosed ({x} : Set (projectiveHypersurface q))) :
    ∃ b : ℕ, ∀ n : ℕ, b ≤ n →
      let L := positiveCartierClass q M n
      ∀ (m : ∀ x : T, L.presheaf.stalk x.val) (hm : ∀ x : T, IsStalkBasis L x.val (m x))
        (c : ∀ x : T, RelativeJetTarget (surfaceMap q) x.val),
      ∃ s : Γ(L, ⊤), ∀ x : T,
        relativeJet (surfaceMap q) x.val ((hm x).coord ((L.presheaf.Γgerm x.val).hom s)) = c x := by
  obtain ⟨b, hb⟩ := exists_interpolate_stalkCoordinates_positiveCartierClass q M T hT 1
  refine ⟨b, ?_⟩
  intro n hn L m hm c
  have hjet (x : T) := relativeJet_surjective_and_ker_of_isClosed (surfaceMap q) x.val (hT _ x.property)
  choose v hv using fun x : T => (hjet x).1 (c x)
  obtain ⟨s, hs⟩ := hb n hn m hm v
  refine ⟨s, fun x => ?_⟩
  have h := ((hjet x).2 _).mpr (hs x)
  exact (sub_eq_zero.mp ((map_sub _ _ _).symm.trans h)).trans (hv x)

#print axioms relativeJet_surjective_and_ker_of_isClosed
#print axioms exists_interpolate_values_positiveCartierClass
#print axioms exists_interpolate_firstJets_positiveCartierClass

end HartshorneC.Full

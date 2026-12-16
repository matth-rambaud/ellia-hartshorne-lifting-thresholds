module

public import HartshorneC.IncidencePrimeCurveLocalJet
public import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.Basic
public import Mathlib.AlgebraicGeometry.Stalk

/-!
# Horizontal first jets at closed points

In a local frame, the equation for a horizontal jet of value `b` prescribes
the residue differential to be `-b • ω`. The two entries determine the first
jet and therefore its class modulo the square of the maximal ideal.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped TensorProduct

namespace HartshorneC.OddHorizontalJet

universe u

open PrimeCurveLocalJet

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] [IsLocalRing A]

/-- The differentials of the local ring after tensoring with its residue field. -/
abbrev ResidueDifferentials := ResidueField A ⊗[A] Ω[A⁄R]

/-- In a frame with connection form `ω`, the section with coordinate `a`
has horizontal first jet of value `b` when `da + b • ω = 0` at the point. -/
def IsHorizontal (b : ResidueField A) (ω : ResidueDifferentials R A) (a : A) : Prop :=
  residue A a = b ∧ differential R A a + b • ω = 0

/-- Horizontality at a prescribed value fixes both entries of the first jet. -/
theorem isHorizontal_iff_jet_eq (b : ResidueField A) (ω : ResidueDifferentials R A) (a : A) :
    IsHorizontal R A b ω a ↔ jet R A a = (b, -(b • ω)) := by
  constructor
  · rintro ⟨hb, hd⟩
    exact Prod.ext hb (eq_neg_of_add_eq_zero_left hd)
  · intro h
    refine ⟨congrArg Prod.fst h, ?_⟩
    rw [show differential R A a = -(b • ω) from congrArg Prod.snd h, neg_add_cancel]

variable [IsLocalRing R] [IsLocalHom (algebraMap R A)]

/-- Congruence modulo the squared maximal ideal preserves the horizontal
equation and the prescribed value. -/
theorem isHorizontal_iff_of_sub_mem_maximalIdeal_sq
    (b : ResidueField A) (ω : ResidueDifferentials R A)
    {a a' : A} (h : a' - a ∈ maximalIdeal A ^ 2) :
    IsHorizontal R A b ω a' ↔ IsHorizontal R A b ω a := by
  have hj : jet R A a' = jet R A a :=
    sub_eq_zero.mp ((map_sub _ _ _).symm.trans (jet_eq_zero_of_mem_maximalIdeal_sq R A h))
  rw [isHorizontal_iff_jet_eq, isHorizontal_iff_jet_eq, hj]

variable [Algebra.IsSeparable (ResidueField R) (ResidueField A)]

/-- At a separable point over a field, a horizontal jet with any prescribed
nonzero value has a unit representative. Its representatives form one class
modulo the squared maximal ideal. -/
theorem exists_unit_horizontal_jet (hR : maximalIdeal R = ⊥)
    (b : ResidueField A) (hb : b ≠ 0) (ω : ResidueDifferentials R A) :
    ∃ a : A, IsUnit a ∧ IsHorizontal R A b ω a ∧
      ∀ a' : A, IsHorizontal R A b ω a' ↔ a' - a ∈ maximalIdeal A ^ 2 := by
  obtain ⟨a, ha⟩ := jet_surjective R A (b, -(b • ω))
  have hs : IsHorizontal R A b ω a := (isHorizontal_iff_jet_eq R A b ω a).mpr ha
  refine ⟨a, (residue_ne_zero_iff_isUnit a).mp (hs.1.symm ▸ hb), hs, fun a' => ?_⟩
  rw [isHorizontal_iff_jet_eq, ← ha, ← sub_eq_zero, ← map_sub, jet_eq_zero_iff R A hR]

section Stalk

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)

/-- The target for a connection form in the local algebra of a morphism
of schemes at a point. -/
abbrev StalkResidueDifferentials :=
  letI : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  ResidueDifferentials (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)

/-- Horizontality with prescribed value in a stalk frame. -/
def IsHorizontalStalkJet (b : X.residueField x)
    (ω : StalkResidueDifferentials f x) (a : X.presheaf.stalk x) : Prop :=
  letI : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  IsHorizontal (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) b ω a

/-- The horizontal equation at a point only depends on the class modulo
the square of the maximal ideal of the stalk. -/
theorem isHorizontalStalkJet_iff_of_sub_mem_maximalIdeal_sq
    (b : X.residueField x) (ω : StalkResidueDifferentials f x)
    {a a' : X.presheaf.stalk x} (h : a' - a ∈ maximalIdeal (X.presheaf.stalk x) ^ 2) :
    IsHorizontalStalkJet f x b ω a' ↔ IsHorizontalStalkJet f x b ω a := by
  let R := Y.presheaf.stalk (f x)
  let A := X.presheaf.stalk x
  let : Algebra R A := (f.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap R A) := show IsLocalHom (f.stalkMap x).hom from inferInstance
  exact isHorizontal_iff_of_sub_mem_maximalIdeal_sq R A b ω h

end Stalk

/-- At a closed point of a scheme locally of finite type over an algebraically
closed field, the prescribed nonzero horizontal jet has a unit lift, unique
modulo the square of the stalk's maximal ideal. -/
theorem exists_unit_horizontal_stalkJet {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X)
    (hx : IsClosed ({x} : Set X)) (b : X.residueField x) (hb : b ≠ 0)
    (ω : StalkResidueDifferentials f x) :
    ∃ a : X.presheaf.stalk x, IsUnit a ∧ IsHorizontalStalkJet f x b ω a ∧
      ∀ a' : X.presheaf.stalk x, IsHorizontalStalkJet f x b ω a' ↔
        a' - a ∈ maximalIdeal (X.presheaf.stalk x) ^ 2 := by
  let R := (Spec (.of k)).presheaf.stalk (f x)
  let A := X.presheaf.stalk x
  let : Algebra R A := (f.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap R A) := show IsLocalHom (f.stalkMap x).hom from inferInstance
  have hfield : IsField R := by
    change IsField ((Spec (.of k)).presheaf.stalk (f x))
    rw [Subsingleton.elim (f x) (IsLocalRing.closedPoint k)]
    exact (stalkClosedPointIso (.of k)).commRingCatIsoToRingEquiv.isField (Field.toIsField k)
  have hR : maximalIdeal R = ⊥ := IsLocalRing.isField_iff_maximalIdeal_eq.mp hfield
  have : LocallyOfFiniteType (f ≫ 𝟙 (Spec (.of k))) := by simpa only [Category.comp_id]
  have : IsIso (f.residueFieldMap x) := isIso_residueFieldMap_of_isClosed f (𝟙 _) x hx
  have he : algebraMap (ResidueField R) (ResidueField A) = (f.residueFieldMap x).hom := by
    apply RingHom.ext
    intro v
    obtain ⟨r, rfl⟩ := residue_surjective v
    rw [IsLocalRing.ResidueField.algebraMap_residue]
    exact (IsLocalRing.ResidueField.map_residue (f.stalkMap x).hom r).symm
  have hs : Function.Surjective (algebraMap (ResidueField R) (ResidueField A)) := by
    rw [he]
    exact (ConcreteCategory.bijective_of_isIso (f.residueFieldMap x)).2
  have : Algebra.IsSeparable (ResidueField R) (ResidueField A) := by
    constructor
    intro a
    obtain ⟨v, rfl⟩ := hs a
    exact isSeparable_algebraMap v
  exact exists_unit_horizontal_jet R A hR b hb ω

#print axioms exists_unit_horizontal_jet
#print axioms isHorizontalStalkJet_iff_of_sub_mem_maximalIdeal_sq
#print axioms exists_unit_horizontal_stalkJet

end HartshorneC.OddHorizontalJet

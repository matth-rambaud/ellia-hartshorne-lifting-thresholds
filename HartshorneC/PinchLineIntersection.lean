module

public import HartshorneC.PinchLineConfiguration
public import HartshorneC.DivisorIntersection

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.ProjectiveCohomology

namespace HartshorneC

/-- The affine intersection cut out successively by the two branch equations. -/
abbrev TwoCutRing {B : Type} [CommRing B] (a b : B) :=
  (B ⧸ Ideal.span ({a} : Set B)) ⧸
    Ideal.span {Ideal.Quotient.mk (Ideal.span ({a} : Set B)) b}

/-- The quotient homomorphism to a two-equation affine intersection. -/
def twoCutMap {B : Type} [CommRing B] (a b : B) : B →+* TwoCutRing a b :=
  (Ideal.Quotient.mk (Ideal.span {Ideal.Quotient.mk (Ideal.span ({a} : Set B)) b})).comp
    (Ideal.Quotient.mk (Ideal.span ({a} : Set B)))

/-- The coefficient homomorphism from a ring of the base to the affine
intersection of the two branches. -/
abbrev twoCutBaseMap (A : Type) {B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (a b : B) : A →+* TwoCutRing a b :=
  (twoCutMap a b).comp (algebraMap A B)

namespace ProjectiveLineLift

/-- If the intersection algebra is the base ring, commuting maps into two
line lifts give a common section over the base. -/
theorem hasCommonSection_of_bijective_algebra_map
    {A C K : Type} [CommRing A] [CommRing C] [Field K] {red : A →+* K}
    {L M : LineFrame K} (P : ProjectiveLineLift red L) (Q : ProjectiveLineLift red M)
    (φ : A →+* C) (hφ : Function.Bijective φ)
    (u : Spec (.of C) ⟶ P.scheme) (v : Spec (.of C) ⟶ Q.scheme)
    (huv : u ≫ P.inclusion = v ≫ Q.inclusion)
    (hbase : (u ≫ P.inclusion) ≫ projModelToSpec A 3 = Spec.map (CommRingCat.ofHom φ)) :
    P.HasCommonSection Q := by
  let e := (RingEquiv.ofBijective φ hφ).toCommRingCatIso
  let s := Spec.map e.inv
  have he : e.hom = CommRingCat.ofHom φ := rfl
  have hs : s ≫ Spec.map (CommRingCat.ofHom φ) = 𝟙 _ := by
    change Spec.map e.inv ≫ Spec.map (CommRingCat.ofHom φ) = 𝟙 _
    rw [← he, ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
  refine ⟨s ≫ (u ≫ P.inclusion), s ≫ u, s ≫ v, ?_, Category.assoc _ _ _, ?_⟩
  · rw [Category.assoc, hbase]
    exact hs
  · rw [Category.assoc, huv]

/-- At a rational transverse special-fibre intersection, commuting maps
from the two-cut affine intersection into the line lifts give a common
section over the truncated DVR. -/
theorem hasCommonSection_after_two_cuts
    {R B K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing B] [Field K]
    (π : R) (hπ : Irreducible π) (n : ℕ)
    [Algebra (Trunc π n) B] [Module.Flat (Trunc π n) B]
    {red : Trunc π n →+* K} {L M : LineFrame K}
    (P : ProjectiveLineLift red L) (Q : ProjectiveLineLift red M) (a b : B)
    (ha : let t := algebraMap (Trunc π n) B (truncMap π n π)
      ∀ x : B, t ∣ a * x → t ∣ x)
    (hb : let t := algebraMap (Trunc π n) B (truncMap π n π)
      ∀ x : B, b * x ∈ Ideal.span ({a, t} : Set B) → x ∈ Ideal.span ({a, t} : Set B))
    (hne : ¬ twoCutBaseMap (Trunc π n) a b (truncMap π n π) ∣ 1)
    (hs : let φ := twoCutBaseMap (Trunc π n) a b
      Function.Surjective
        ((Ideal.Quotient.mk (Ideal.span {φ (truncMap π n π)})).comp φ))
    (u : Spec (.of (TwoCutRing a b)) ⟶ P.scheme)
    (v : Spec (.of (TwoCutRing a b)) ⟶ Q.scheme)
    (huv : u ≫ P.inclusion = v ≫ Q.inclusion)
    (hbase : (u ≫ P.inclusion) ≫ projModelToSpec (Trunc π n) 3 =
      Spec.map (CommRingCat.ofHom (twoCutBaseMap (Trunc π n) a b))) :
    P.HasCommonSection Q :=
  P.hasCommonSection_of_bijective_algebra_map Q _
    (trunc_bijective_after_two_cuts π hπ n a b ha hb hne hs) u v huv hbase

end ProjectiveLineLift

end HartshorneC

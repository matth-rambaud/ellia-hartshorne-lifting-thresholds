module

public import HartshorneC.OddFormalReduction
public import HartshorneC.OddFormalSchemeLift
public import HartshorneC.IncidenceLegendreAffineFrobenius

/-!
# Formal substitution for a hypothetical projective Frobenius lift
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HartshorneC.OddLegendre.FormalChart

open PowerSeries
open IncidenceLegendre (affineFrobenius)

universe u

variable {R k : Type u} [CommRing R] [Field k]
variable (p : ℕ) [Fact p.Prime] [CharP k p] {red : R →+* k}

private def affineFrobeniusAlg (param : k) :
    AffineRing (frobenius k p param) →ₐ[k] AffineRing param :=
  { (affineFrobenius p param).hom with
    commutes' := fun r => IncidenceLegendre.affineFrobenius_constants p param r }

/-- Restriction of a projective Frobenius lift gives the formal substitution
once its coefficient maps have been compared with the series charts. -/
theorem schemeFrobeniusLift_subst_of_coefficient_maps (hr : ExactPrimeReduction red p)
    (hsurj : Function.Surjective red) (hp₂ : p ≠ 2) {param a : k} (c : FormalChart param a)
    {paramW aW paramW' aW' : R} (s : FormalChart paramW aW) (t : FormalChart paramW' aW')
    (hp : red paramW = param) (hp' : red paramW' = frobenius k p param) (ha' : red aW' = a ^ p)
    (ht : (t.y : PowerSeries R).map red = ((c.map (frobenius k p)).y : PowerSeries k))
    (hρ : (PowerSeries.map red).comp s.toPowerSeries.toRingHom =
      c.toPowerSeries.toRingHom.comp (affineMapTo red paramW hp).hom)
    (hX : (affineMapTo red paramW' hp').hom (affineX paramW') = affineX (frobenius k p param))
    (hY : (affineMapTo red paramW' hp').hom (affineY paramW') = affineY (frobenius k p param))
    (hC : ∀ r, (affineMapTo red paramW' hp').hom (algebraMap R (AffineRing paramW') r) =
      algebraMap k (AffineRing (frobenius k p param)) (red r))
    (F : (IncidenceLegendre.family paramW).total ⟶ (IncidenceLegendre.family paramW').total)
    (hbase : F ≫ (IncidenceLegendre.family paramW').map = (IncidenceLegendre.family paramW).map)
    (hF : familyMapTo red paramW hp ≫ F =
      IncidenceLegendre.relativeFrobenius p param ≫ familyMapTo red paramW' hp') :
    ∃ G : AffineRing paramW' →ₐ[R] AffineRing paramW,
      Spec.map (CommRingCat.ofHom G.toRingHom) ≫ IncidenceLegendre.affineChart paramW' =
        IncidenceLegendre.affineChart paramW ≫ F ∧
      (s.pulledParameter aW' G).map red = PowerSeries.X ^ p ∧
      ∃ hsub : HasSubst (s.pulledParameter aW' G),
        s.toPowerSeries.comp G = (substAlgHom hsub).comp t.toPowerSeries := by
  have hn (r : R) (h : red r = 0) : IsNilpotent r := by
    obtain ⟨z, rfl⟩ := (hr.kernel_eq_multiples r).mp h
    exact ⟨2, by rw [mul_pow, hr.prime_sq_eq_zero, zero_mul]⟩
  obtain ⟨G, hG, hGr⟩ := exists_affineLift red hsurj hn hp hp' F _
    (affineFrobenius p param) hbase hF (IncidenceLegendre.affineChart_relativeFrobenius p param)
  have hx₀ : affineFrobeniusAlg p param (affineX (frobenius k p param)) = affineX param ^ p :=
    IncidenceLegendre.affineFrobenius_x p param
  have hy₀ : affineFrobeniusAlg p param (affineY (frobenius k p param)) = affineY param ^ p :=
    IncidenceLegendre.affineFrobenius_y p param
  refine ⟨G, hG, affineLift_subst_of_square p hr hsurj hp₂ c s t ha' ht G (affineFrobeniusAlg p param)
    (affineMapTo red paramW hp).hom (affineMapTo red paramW' hp').hom hρ hX hY hC hx₀ hy₀ ?_⟩
  exact hGr

#print axioms schemeFrobeniusLift_subst_of_coefficient_maps

end HartshorneC.OddLegendre.FormalChart

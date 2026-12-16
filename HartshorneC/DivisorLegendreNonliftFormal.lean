module

public import HartshorneC.OddFormalFrobenius
public import HartshorneC.OddFormalActual

/-! Formal substitution for a hypothetical lift of relative Frobenius. -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HartshorneC.OddLegendre.FormalChart

open PowerSeries
open IncidenceLegendre (affineRing affineFrobenius)

universe u

variable {R k : Type u} [CommRing R] [Field k]
variable (p : ℕ) [Fact p.Prime] [CharP k p] {red : R →+* k}

private def relativeFrobeniusAlgebra (param : k) :
    AffineRing (frobenius k p param) →ₐ[k] AffineRing param :=
  { (affineFrobenius p param).hom with
    commutes' := fun r => IncidenceLegendre.affineFrobenius_constants p param r }

private theorem affineLift_subst_of_category_square (hr : ExactPrimeReduction red p)
    (hsurj : Function.Surjective red) (hp₂ : p ≠ 2) {param a : k} {paramW aW paramW' aW' : R}
    (c : FormalChart param a) (s : FormalChart paramW aW) (t : FormalChart paramW' aW')
    (ha' : red aW' = a ^ p)
    (ht : (t.y : PowerSeries R).map red = ((c.map (frobenius k p)).y : PowerSeries k))
    (G : AffineRing paramW' →ₐ[R] AffineRing paramW)
    (ρ : affineRing paramW ⟶ affineRing param)
    (ρ' : affineRing paramW' ⟶ affineRing (frobenius k p param))
    (hρ : (PowerSeries.map red).comp s.toPowerSeries.toRingHom =
      c.toPowerSeries.toRingHom.comp ρ.hom)
    (hX : ρ' (IncidenceLegendre.affineX paramW') = IncidenceLegendre.affineX (frobenius k p param))
    (hY : ρ' (IncidenceLegendre.affineY paramW') = IncidenceLegendre.affineY (frobenius k p param))
    (hC : ∀ r, ρ' (algebraMap R (IncidenceLegendre.curve paramW').toAffine.CoordinateRing r) =
      algebraMap k (IncidenceLegendre.curve (frobenius k p param)).toAffine.CoordinateRing (red r))
    (hG : ρ.hom.comp G.toRingHom = (affineFrobenius p param).hom.comp ρ'.hom) :
    (s.pulledParameter aW' G).map red = PowerSeries.X ^ p ∧
      ∃ hsub : HasSubst (s.pulledParameter aW' G),
        s.toPowerSeries.comp G = (substAlgHom hsub).comp t.toPowerSeries :=
  affineLift_subst_of_square p hr hsurj hp₂ c s t ha' ht G (relativeFrobeniusAlgebra p param)
    ρ.hom ρ'.hom hρ hX hY hC (IncidenceLegendre.affineFrobenius_x p param)
    (IncidenceLegendre.affineFrobenius_y p param) hG

/-- A projective lift of relative Frobenius acts on the affine formal
charts by substitution at a parameter reducing to the pth power of the
source parameter. -/
theorem schemeFrobeniusLift_subst (hr : ExactPrimeReduction red p)
    (hsurj : Function.Surjective red) (hp₂ : p ≠ 2) {param a : k}
    {paramW aW paramW' aW' : R} (c : FormalChart param a)
    (s : FormalChart paramW aW) (t : FormalChart paramW' aW')
    (hp : red paramW = param) (hp' : red paramW' = frobenius k p param)
    (ha : red aW = a) (ha' : red aW' = a ^ p)
    (hs : (s.y : PowerSeries R).map red = (c.y : PowerSeries k))
    (ht : (t.y : PowerSeries R).map red = ((c.map (frobenius k p)).y : PowerSeries k))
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
  exact ⟨G, hG, affineLift_subst_of_category_square p hr hsurj hp₂ c s t ha' ht G
    (affineMapTo red paramW hp) (affineMapTo red paramW' hp')
    (affineMapTo_comp_chart red hp ha s c hs)
    (affineMapTo_x red paramW' hp') (affineMapTo_y red paramW' hp')
    (affineMapTo_constants red paramW' hp') hGr⟩

#print axioms schemeFrobeniusLift_subst

end HartshorneC.OddLegendre.FormalChart

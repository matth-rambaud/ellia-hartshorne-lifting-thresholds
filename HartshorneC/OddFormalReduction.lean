module

public import HartshorneC.OddFormalMorphism

/-!
# Reduction and substitution in formal Legendre coordinates

Coefficient comparison is expressed on constants and the two affine
coordinate generators, independently of how the coefficient map is presented.
-/

@[expose] public noncomputable section

namespace HartshorneC.OddLegendre.FormalChart

open PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem affineRingHom_ext {param : R} {A : Type*} [CommRing A]
    {f g : AffineRing param →+* A}
    (hc : ∀ r, f (algebraMap R (AffineRing param) r) = g (algebraMap R (AffineRing param) r))
    (hx : f (affineX param) = g (affineX param))
    (hy : f (affineY param) = g (affineY param)) : f = g := by
  exact AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun r => hc r) hx) hy

/-- Compatibility of formal evaluation with a coefficient map can be checked
on constants and on the two affine coordinates. -/
theorem map_comp_chart_of_coordinates (f : R →+* S) {param a : R} {param₀ a₀ : S}
    (ha : f a = a₀)
    (s : FormalChart param a) (c : FormalChart param₀ a₀)
    (hy : (s.y : PowerSeries R).map f = (c.y : PowerSeries S))
    (ρ : AffineRing param →+* AffineRing param₀)
    (hC : ∀ r, ρ (algebraMap R (AffineRing param) r) = algebraMap S (AffineRing param₀) (f r))
    (hX : ρ (affineX param) = affineX param₀)
    (hY : ρ (affineY param) = affineY param₀) :
    (PowerSeries.map f).comp s.toPowerSeries.toRingHom = c.toPowerSeries.toRingHom.comp ρ := by
  apply affineRingHom_ext
  · intro r
    change (s.toPowerSeries (algebraMap R (AffineRing param) r)).map f =
      c.toPowerSeries (ρ (algebraMap R (AffineRing param) r))
    rw [hC, AlgHom.commutes, AlgHom.commutes]
    exact map_C f r
  · change (s.toPowerSeries (affineX param)).map f = c.toPowerSeries (ρ (affineX param))
    rw [toPowerSeries_affineX, hX, toPowerSeries_affineX]
    simp [x, ha]
  · change (s.toPowerSeries (affineY param)).map f = c.toPowerSeries (ρ (affineY param))
    rw [hY, toPowerSeries_affineY, toPowerSeries_affineY]
    exact hy

variable {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] {red : R →+* k}

/-- An affine map which reduces to the pth-power coordinate map induces the
corresponding formal substitution. The coefficient maps are specified on
constants and affine generators. -/
theorem affineLift_subst_of_square (hr : ExactPrimeReduction red p)
    (hsurj : Function.Surjective red) (hp₂ : p ≠ 2) {param a param' : k} {paramW aW paramW' aW' : R}
    (c : FormalChart param a) (s : FormalChart paramW aW)
    (t : FormalChart paramW' aW') (ha' : red aW' = a ^ p)
    (ht : (t.y : PowerSeries R).map red = ((c.map (frobenius k p)).y : PowerSeries k))
    (F : AffineRing paramW' →ₐ[R] AffineRing paramW)
    (G₀ : AffineRing param' →ₐ[k] AffineRing param)
    (ρ : AffineRing paramW →+* AffineRing param) (ρ' : AffineRing paramW' →+* AffineRing param')
    (hρ : (PowerSeries.map red).comp s.toPowerSeries.toRingHom = c.toPowerSeries.toRingHom.comp ρ)
    (hrX : ρ' (affineX paramW') = affineX param')
    (hrY : ρ' (affineY paramW') = affineY param')
    (hrC : ∀ v, ρ' (algebraMap R (AffineRing paramW') v) = algebraMap k (AffineRing param') (red v))
    (hx : G₀ (affineX param') = affineX param ^ p)
    (hy : G₀ (affineY param') = affineY param ^ p)
    (hF : ρ.comp F.toRingHom = G₀.toRingHom.comp ρ') :
    (s.pulledParameter aW' F).map red = PowerSeries.X ^ p ∧
      ∃ hsub : HasSubst (s.pulledParameter aW' F),
        s.toPowerSeries.comp F = (substAlgHom hsub).comp t.toPowerSeries := by
  have hred (z : AffineRing paramW') :
      (s.toPowerSeries (F z)).map red = c.toPowerSeries (G₀ (ρ' z)) := by
    change (((PowerSeries.map red).comp s.toPowerSeries.toRingHom).comp F.toRingHom) z =
      (c.toPowerSeries.toRingHom.comp (G₀.toRingHom.comp ρ')) z
    rw [hρ, RingHom.comp_assoc, hF]
  let : CharP (PowerSeries k) p := charP_of_injective_ringHom PowerSeries.C_injective p
  have hu : (s.pulledParameter aW' F).map red = PowerSeries.X ^ p := by
    rw [pulledParameter, hred, affineParameter, map_sub ρ', hrX, hrC, map_sub G₀, hx,
      AlgHom.commutes G₀, map_sub c.toPowerSeries, map_pow c.toPowerSeries, toPowerSeries_affineX,
      AlgHom.commutes c.toPowerSeries]
    change (C a + PowerSeries.X) ^ p - C (red aW') = _
    rw [ha', add_pow_char _ _ p, ← map_pow]
    ring
  have hy' : (s.toPowerSeries (F (affineY paramW'))).map red = (c.y : PowerSeries k) ^ p := by
    rw [hred, hrY, hy, map_pow, toPowerSeries_affineY]
  exact ⟨hu, affineLift_subst p hr hsurj hp₂ c s t ht F hu hy'⟩

#print axioms map_comp_chart_of_coordinates
#print axioms affineLift_subst_of_square

end HartshorneC.OddLegendre.FormalChart

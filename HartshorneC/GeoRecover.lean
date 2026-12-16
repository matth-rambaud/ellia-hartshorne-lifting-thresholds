module
public import HartshorneC.PinchGeoCurve
public import HartshorneC.OddGraphLine
public import HartshorneC.OddShearFrobenius
public import HartshorneC.DivisorGeoVanishing

/-! Recovering the original curve from a flat lifted divisor. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Padic
open Stacks.Divisors Stacks.ProjectiveCohomology
open AlgebraicGeometry.ProjectiveSpectrum.Proj
namespace HartshorneC.Geo
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem recover_embedding {A k : Type} [CommRing A] [Field k]
    (red : A →+* k) {d : ℕ} {a : grading k d} {b : grading A d}
    {g : projectiveHypersurface a ⟶ projectiveHypersurface b}
    (hs : IsPullback g (surfaceMap a) (surfaceMap b) (Spec.map (CommRingCat.ofHom red)))
    (hg : g ≫ projectiveHypersurfaceι b = projectiveHypersurfaceι a ≫ modRed red)
    {Y : Scheme} (j : Y ⟶ projectiveHypersurface a) [IsClosedImmersion j]
    (D : (projectiveHypersurface b).IdealSheafData) (hD : D.comap g = j.ker)
    [Flat (D.subschemeι ≫ surfaceMap b)] :
    HasFlatEmbeddedLift ((j ≫ projectiveHypersurfaceι a) ≫ (projectiveModelIso (.of k)).inv)
      (CommRingCat.ofHom red) := by
  obtain ⟨u,hu⟩ := OddGraph.exists_isPullback_of_comap_eq_ker j D hD
  let i := projectiveHypersurfaceι a ≫ (projectiveModelIso (.of k)).inv
  let t := projectiveHypersurfaceι b ≫ (projectiveModelIso (.of A)).inv
  have he : g ≫ t = i ≫ ambientMap (CommRingCat.ofHom red) := by
    unfold i t
    rw [← Category.assoc, hg, Category.assoc, Category.assoc]
    exact congrArg (projectiveHypersurfaceι a ≫ ·) (projectiveModelIso_inv_naturality _)
  have hc : IsPullback g i t (ambientMap (CommRingCat.ofHom red)) := by
    apply IsPullback.of_bot _ he (ambientMap_cartesian _)
    unfold i t
    rw [Category.assoc, Category.assoc, projectiveModelIso_inv_structure,
      projectiveModelIso_inv_structure]
    exact hs
  rw [Category.assoc]
  refine ⟨D.subscheme,D.subschemeι ≫ t,u,by unfold t; infer_instance,?_,hu.paste_vert hc⟩
  unfold t
  rw [Category.assoc, Category.assoc, projectiveModelIso_inv_structure]
  exact inferInstanceAs (Flat (D.subschemeι ≫ surfaceMap b))

theorem modRed_id (k : Type) [Field k] : modRed (RingHom.id k) = 𝟙 _ := by
  refine Eq.trans (Proj_map_congr (polyGradedMap (Fin (3 + 1)) (RingHom.id k))
    (GradedRingHom.id _) _ (by simp) (polyGradedMap_id ..)) ?_
  exact AlgebraicGeometry.Proj.map_id

theorem to_trunc {p : ℕ} [Fact p.Prime] {C : Scheme} {i : C ⟶ P3 (.of (ZMod p))}
    {n : ℕ} (hn : 0 < n) (r : ZMod (p ^ n) →+* ZMod p)
    (hπ : (PadicInt.toZMod : ℤ_[p] →+* ZMod p) p = 0)
    (h : HasFlatEmbeddedLift i (CommRingCat.ofHom r)) :
    HasFlatEmbeddedLift i (CommRingCat.ofHom (truncRed PadicInt.toZMod hπ hn)) := by
  have hz : ((p ^ n : ℕ) : Trunc (p : ℤ_[p]) n) = 0 := by
    rw [← map_natCast (truncMap (p : ℤ_[p]) n), Nat.cast_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  apply h.restrict (CommRingCat.ofHom (ZMod.castHom (ringChar.dvd hz) _))
  rw [← CommRingCat.ofHom_comp]
  exact congrArg CommRingCat.ofHom (Subsingleton.elim _ _)

theorem from_trunc {p : ℕ} [Fact p.Prime] {C : Scheme} {i : C ⟶ P3 (.of (ZMod p))}
    {n : ℕ} (hn : 0 < n) (r : ZMod (p ^ n) →+* ZMod p)
    (hπ : (PadicInt.toZMod : ℤ_[p] →+* ZMod p) p = 0)
    (h : HasFlatEmbeddedLift i (CommRingCat.ofHom (truncRed PadicInt.toZMod hπ hn))) :
    HasFlatEmbeddedLift i (CommRingCat.ofHom r) := by
  let t : Trunc (p : ℤ_[p]) n →+* ZMod (p ^ n) :=
    Ideal.Quotient.lift _ (PadicInt.toZModPow n) (by
      intro x hx
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]; exact hx)
  apply h.restrict (CommRingCat.ofHom t)
  rw [← CommRingCat.ofHom_comp]
  apply congrArg CommRingCat.ofHom
  apply Ideal.Quotient.ringHom_ext
  let φ := r.comp (PadicInt.toZModPow n)
  change φ = PadicInt.toZMod
  apply RingHom.ext
  intro x
  have he : x - ((PadicInt.toZMod x).val : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at he
  obtain ⟨y,hy⟩ := he
  have hφ := congrArg φ hy
  rw [map_sub, map_mul, map_natCast, map_natCast, CharP.cast_eq_zero (ZMod p) p, zero_mul, ZMod.natCast_zmod_val] at hφ
  exact sub_eq_zero.mp hφ
#print axioms recover_embedding
#print axioms from_trunc
end HartshorneC.Geo

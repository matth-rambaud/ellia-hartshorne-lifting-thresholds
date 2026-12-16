module

public import HartshorneC.IncidenceBertiniSmooth
public import HartshorneC.PinchLinePoint

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.ProjectiveChart Stacks.ProjectiveCohomology

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k]

/-- Graded substitution (X_imapsto v_i T) for the point represented by
the vector `v`. -/
def vectorGradedMap {n : ℕ} (v : Fin n → k) :
    homogeneousSubmodule (Fin n) k →+*ᵍ homogeneousSubmodule (Fin 1) k where
  toRingHom := eval₂Hom C (fun i => C (v i) * X 0)
  map_mem {d q} hq := by
    have h := ((MvPolynomial.mem_homogeneousSubmodule d q).mp hq).eval₂ C (fun i => C (v i) * X 0)
      (isHomogeneous_C (Fin 1)) (fun _ => isHomogeneous_C_mul_X _ _)
    exact (MvPolynomial.mem_homogeneousSubmodule d _).mpr
      (by simpa only [one_mul, coe_eval₂Hom] using h)

@[simp] theorem vectorGradedMap_C {n : ℕ} (v : Fin n → k) (a : k) :
    vectorGradedMap v (C a) = C a := eval₂Hom_C _ _ _

@[simp] theorem vectorGradedMap_X {n : ℕ} (v : Fin n → k) (i : Fin n) :
    vectorGradedMap v (X i) = C (v i) * X 0 := eval₂Hom_X' _ _ _

theorem vectorGradedMap_surjective {n : ℕ} {v : Fin n → k} {i : Fin n} (hi : v i ≠ 0) :
    Function.Surjective (vectorGradedMap v) := by
  let e : MvPolynomial (Fin 1) k →+* MvPolynomial (Fin n) k :=
    eval₂Hom C fun _ => C ((v i)⁻¹) * X i
  have h : (vectorGradedMap v).toRingHom.comp e = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [e, eval₂Hom_C]
    · intro j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change vectorGradedMap v (e (X 0)) = X 0
      rw [show e (X 0) = C ((v i)⁻¹) * X i from eval₂Hom_X' _ _ _,
        map_mul, vectorGradedMap_C, vectorGradedMap_X, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ hi, map_one, one_mul]
  intro q
  exact ⟨e q, DFunLike.congr_fun h q⟩

theorem vectorGradedMap_comp_line (A : LineFrame k) (a b : k) :
    (vectorGradedMap ![a, b]).comp A.lineGradedMap = vectorGradedMap (A.atCoords a b) := by
  have h : ((vectorGradedMap ![a, b]).comp A.lineGradedMap).toRingHom =
      (vectorGradedMap (A.atCoords a b)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change vectorGradedMap ![a, b] (A.lineGradedMap (C r)) = _
      simp
    · intro i
      change vectorGradedMap ![a, b] (A.lineGradedMap (X i)) =
        vectorGradedMap (A.atCoords a b) (X i)
      simp only [LineFrame.lineGradedMap_X, LineFrame.coordImage, map_add, map_mul,
        vectorGradedMap_C, vectorGradedMap_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, LineFrame.atCoords, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  exact DFunLike.ext _ _ fun q => DFunLike.congr_fun h q

/-- A nonzero common vector provides a rational point on the intersection
of the two actual embedded projective lines. -/
theorem LineFrame.UnitMinor.exists_common_rational_point {A B : LineFrame k}
    (P : A.UnitMinor) (Q : B.UnitMinor) {w : Fin 4 → k} (hw : w ≠ 0)
    (hwA : w ∈ A.frameSpan) (hwB : w ∈ B.frameSpan) :
    ∃ (u v : Spec (.of k) ⟶ polynomialP1 (.of k)), u ≫ P.embedding = v ≫ Q.embedding := by
  obtain ⟨a, b, hab⟩ := (A.mem_frameSpan_iff _).mp hwA
  obtain ⟨c, d, hcd⟩ := (B.mem_frameSpan_iff _).mp hwB
  have hA : ∃ i : Fin 2, ![a, b] i ≠ 0 := by
    by_contra! h
    apply hw
    rw [← hab]
    simp [LineFrame.atCoords, show a = 0 from h 0, show b = 0 from h 1]
  have hB : ∃ i : Fin 2, ![c, d] i ≠ 0 := by
    by_contra! h
    apply hw
    rw [← hcd]
    simp [LineFrame.atCoords, show c = 0 from h 0, show d = 0 from h 1]
  let T := AlgebraicGeometry.Proj (homogeneousSubmodule (Fin 1) k)
  let U : T.Opens := Proj.basicOpen _ (X (0 : Fin 1))
  have ha : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _
    (X_mem_degree_one k (0 : Fin 1)) Nat.one_pos
  let e : Γ(T, U) ≃+* k :=
    (sectionsChartEquiv k (0 : Fin 1)).symm.trans (isEmptyRingEquiv k (Fin 0))
  let t : Spec (.of k) ⟶ T := Spec.map (CommRingCat.ofHom e.toRingHom) ≫ ha.fromSpec
  let ψA := vectorGradedMap ![a, b]
  let ψB := vectorGradedMap ![c, d]
  let hψA := Proj.irrelevant_le_map_of_surjective ψA
    (vectorGradedMap_surjective hA.choose_spec)
  let hψB := Proj.irrelevant_le_map_of_surjective ψB
    (vectorGradedMap_surjective hB.choose_spec)
  refine ⟨t ≫ Proj.map ψA hψA, t ≫ Proj.map ψB hψB, ?_⟩
  have hcomp : ψA.comp A.lineGradedMap = ψB.comp B.lineGradedMap := by
    rw [vectorGradedMap_comp_line, vectorGradedMap_comp_line, hab, hcd]
  simp only [Category.assoc, embedding, ← Proj.map_comp]
  have map_eq (f g : grading k →+*ᵍ homogeneousSubmodule (Fin 1) k)
      (hf : HomogeneousIdeal.irrelevant _ ≤ (HomogeneousIdeal.irrelevant _).map f)
      (hg : HomogeneousIdeal.irrelevant _ ≤ (HomogeneousIdeal.irrelevant _).map g)
      (he : f = g) : Proj.map f hf = Proj.map g hg := by
    subst g
    rfl
  rw [map_eq _ _ _ _ hcomp]

end HartshorneC

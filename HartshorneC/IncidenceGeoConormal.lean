module
public import HartshorneC.IncidenceGeoChart
public import StacksFrontier.AlgebraicGeometry.ProjectiveChart.HypersurfaceChart
public import StacksFrontier.RingTheory.Smooth.Conormal

@[expose] public noncomputable section

open MvPolynomial TensorProduct KaehlerDifferential

namespace HartshorneC

set_option maxHeartbeats 800000 in
/-- At a point whose relative cotangent fibre has dimension at most one,
the gradients of the affine ideal span at least two dimensions. -/
theorem incidenceGeo_affineGradientRank
    {k B K : Type} [Field k] [CommRing B] [Field K]
    [Algebra k B] [Algebra B K] [Algebra (MvPolynomial (Fin 3) k) B]
    [IsScalarTower k (MvPolynomial (Fin 3) k) B]
    (hs : Function.Surjective (algebraMap (MvPolynomial (Fin 3) k) B))
    (hΩ : Module.finrank K (K ⊗[B] Ω[B⁄k]) ≤ 1) :
    let A := MvPolynomial (Fin 3) k
    let W := Submodule.span K (Set.range fun g : RingHom.ker (algebraMap A B) =>
      fun l => algebraMap B K (algebraMap A B (pderiv l (g : A))))
    2 ≤ Module.finrank K W := by
  classical
  let A := MvPolynomial (Fin 3) k
  let W := Submodule.span K (Set.range fun g : RingHom.ker (algebraMap A B) =>
    fun l => algebraMap B K (algebraMap A B (pderiv l (g : A))))
  let q := mapBaseChange k A B
  let Q := q.baseChange K
  let b := ((mvPolynomialBasis k (Fin 3)).baseChange B).baseChange K
  let E := b.equivFun
  have hq : Function.Surjective q := mapBaseChange_surjective k A B hs
  have hQ : Function.Surjective Q := LinearMap.lTensor_surjective K hq
  have hex : Function.Exact (q.ker.subtype.baseChange K) Q := by
    let N := B ⊗[A] Ω[A⁄k]
    let P := Ω[B⁄k]
    have h : Function.Exact (q.ker.subtype : q.ker →ₗ[B] N) (q : N →ₗ[B] P) :=
      LinearMap.exact_subtype_ker_map q
    have hh := lTensor_exact (R := B) (M := q.ker) (N := N) (P := P) (f := q.ker.subtype) (g := q) K h hq
    intro x
    exact hh x
  have hsub : ∀ t : K ⊗[B] q.ker, E ((q.ker.subtype.baseChange K) t) ∈ W := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simpa only [map_add] using W.add_mem hx hy
    | tmul c x =>
      obtain ⟨y, hy⟩ := (exact_kerCotangentToTensor_mapBaseChange k A B hs x).mp x.property
      obtain ⟨g, rfl⟩ := (RingHom.ker (algebraMap A B)).toCotangent_surjective y
      rw [kerCotangentToTensor_toCotangent] at hy
      rw [LinearMap.baseChange_tmul]
      change E (c ⊗ₜ[B] (x : B ⊗[A] Ω[A⁄k])) ∈ W
      rw [← hy]
      have he : E (c ⊗ₜ[B] ((1 : B) ⊗ₜ[A] D k A g)) =
          c • (fun l => algebraMap B K (algebraMap A B (pderiv l (g : A)))) := by
        funext l
        change b.repr _ l = _
        rw [Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul,
          mvPolynomialBasis_repr_apply]
        simp [A, Algebra.smul_def, mul_comm]
      rw [he]
      exact W.smul_mem c (Submodule.subset_span (Set.mem_range_self g))
  let T : Q.ker →ₗ[K] W := (E.toLinearMap.comp Q.ker.subtype).codRestrict W fun x => by
    obtain ⟨t, ht⟩ := (hex x).mp x.property
    change E x.val ∈ W
    rw [← ht]
    exact hsub t
  have hT : Function.Injective T := fun x y hxy =>
    Subtype.ext (E.injective (congrArg Subtype.val hxy))
  have hbound := LinearMap.finrank_le_finrank_of_injective hT
  have hfin := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hQ, finrank_top, Module.finrank_eq_card_basis b,
    Fintype.card_fin] at hfin
  change 2 ≤ Module.finrank K W
  omega


/-- The rank bound supplies two equations themselves with independent gradients. -/
theorem incidenceGeo_twoAffineDirections
    {k B K : Type} [Field k] [CommRing B] [Field K]
    [Algebra k B] [Algebra B K] [Algebra (MvPolynomial (Fin 3) k) B]
    [IsScalarTower k (MvPolynomial (Fin 3) k) B]
    (hs : Function.Surjective (algebraMap (MvPolynomial (Fin 3) k) B))
    (hΩ : Module.finrank K (K ⊗[B] Ω[B⁄k]) ≤ 1) :
    let A := MvPolynomial (Fin 3) k
    ∃ G : Fin 2 → RingHom.ker (algebraMap A B),
      LinearIndependent K (fun a l =>
        algebraMap B K (algebraMap A B (pderiv l (G a : A)))) := by
  classical
  let A := MvPolynomial (Fin 3) k
  let J := RingHom.ker (algebraMap A B)
  let g (G : J) (l : Fin 3) := algebraMap B K (algebraMap A B (pderiv l (G : A)))
  let W := Submodule.span K (Set.range g)
  let v (G : J) : W := ⟨g G, Submodule.subset_span (Set.mem_range_self G)⟩
  have hW : 2 ≤ Module.finrank K W := incidenceGeo_affineGradientRank hs hΩ
  have hspan : Submodule.span K (Set.range v) = ⊤ := by
    apply Submodule.map_injective_of_injective W.subtype_injective
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    rfl
  obtain ⟨ι, a, _, hsp, hli⟩ := exists_linearIndependent' K v
  let b := Module.Basis.mk hli (by rw [hsp, hspan])
  let : Finite ι := Module.Finite.finite_basis b
  let : Fintype ι := Fintype.ofFinite ι
  have hb : Module.finrank K W = Fintype.card ι := Module.finrank_eq_card_basis b
  let e : Fin 2 ↪ ι :=
    (Fin.castLEEmb (show 2 ≤ Fintype.card ι from hb ▸ hW)).trans (Fintype.equivFin ι).symm.toEmbedding
  refine ⟨a ∘ e, ?_⟩
  exact (hli.comp e e.injective).map' W.subtype (by simp)


open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj CategoryTheory
open Stacks.ProjectiveChart Stacks.ProjectiveCohomology

attribute [local instance] MvPolynomial.gradedAlgebra

set_option maxHeartbeats 800000 in
/-- At a point of a coordinate chart whose cotangent fibre has dimension at
most one, two homogeneous projective ideal equations have independent
ambient gradients. -/
theorem incidenceGeo_twoProjectiveDirections {k K : Type} [Field k] [Field K]
    {C : Scheme} (i : C ⟶ polynomialP3 (.of k)) [IsClosedImmersion i] (j : Fin 4)
    (point : Γ(C, subschemeChart i j) →+* K)
    (hΩ : let B := Γ(C, subschemeChart i j)
      let : Algebra B K := point.toAlgebra
      let : Algebra k B := ((chartPresentation i j).comp MvPolynomial.C).toAlgebra
      Module.finrank K (K ⊗[B] Ω[B⁄k]) ≤ 1) :
    let τ := chartPresentation i j
    let f := point.comp (τ.comp MvPolynomial.C)
    let v := j.insertNth 1 (fun l => point (τ (X l)))
    ∃ (d : Fin 2 → ℕ) (F : ∀ a, grading k (d a • 1)),
      (∀ a, (F a : Poly k) ∈ idealOfClosedSubscheme (grading k) i) ∧
      (∀ a, eval₂ f v (F a : Poly k) = 0) ∧
      LinearIndependent K (fun a l => eval₂ f v (pderiv l (F a : Poly k))) := by
  classical
  let A := MvPolynomial (Fin 3) k
  let B := Γ(C, subschemeChart i j)
  let τ : A →+* B := chartPresentation i j
  let : Algebra B K := point.toAlgebra
  let : Algebra A B := τ.toAlgebra
  let : Algebra k B := (τ.comp MvPolynomial.C).toAlgebra
  let : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f := point.comp (τ.comp MvPolynomial.C)
  let z (l : Fin 3) := point (τ (X l))
  let v : Fin 4 → K := j.insertNth 1 z
  have heval : eval₂Hom f z = point.comp τ := by
    ext r
    · simp [f]
    · simp [z]
  obtain ⟨G, hG⟩ := incidenceGeo_twoAffineDirections
    (B := B) (K := K) (chartPresentation_surjective i j) hΩ
  have hg (a : Fin 2) :
      sectionsChartEquiv k j (G a : A) ∈
        RingHom.ker (i.app (projectiveCoordinateChart k j).val).hom := (G a).property
  have hlift (a : Fin 2) := (incidenceGeo_exists_dehomogeneousIdeal i j (G a : A)).mp (hg a)
  choose d F hF hdehom using hlift
  refine ⟨d, F, hF, ?_, ?_⟩
  · intro a
    change eval₂ f (j.insertNth 1 z) (F a : Poly k) = 0
    rw [← eval₂_dehomCoeff, hdehom]
    change eval₂Hom f z (G a : A) = 0
    rw [heval, RingHom.comp_apply]
    have hz : τ (G a : A) = 0 := (G a).property
    rw [hz, map_zero]
  · let L : (Fin 4 → K) →ₗ[K] (Fin 3 → K) :=
      LinearMap.pi fun l => LinearMap.proj (j.succAbove l)
    have hcomp (a : Fin 2) :
        L (fun l => eval₂ f v (pderiv l (F a : Poly k))) =
          fun l => algebraMap B K (algebraMap A B (pderiv l (G a : A))) := by
      funext l
      change eval₂ f (j.insertNth 1 z) (pderiv (j.succAbove l) (F a : Poly k)) = _
      rw [← eval₂_dehomCoeff, ← pderiv_dehomogenization, hdehom]
      exact DFunLike.congr_fun heval _
    apply LinearIndependent.of_comp L
    change LinearIndependent K (fun a => L (fun l => eval₂ f v (pderiv l (F a : Poly k))))
    simp_rw [hcomp]
    exact hG

end HartshorneC

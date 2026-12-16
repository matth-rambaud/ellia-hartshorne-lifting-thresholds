module

public import HartshorneC.PinchTwistScalars
public import HartshorneC.DivisorFibre
public import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.ProjectiveCohomology Stacks.AlgebraicGeometry.PullbackUnit

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

section LiftForms

variable {A k : Type} [CommRing A] [CommRing k]
    (red : A →+* k)
    {X X₀ : Scheme} {i : X ⟶ polynomialP3 (.of A)} {i₀ : X₀ ⟶ polynomialP3 (.of k)}
    {u : X₀ ⟶ X}

private theorem fibre_evalForm_surjective (hred : Function.Surjective red)
    (h : u ≫ i = i₀ ≫ modRed red) (d : ℕ)
    (hs : Function.Surjective (pullbackGlobalSections i₀ (twistingSheaf (grading k) (d : ℤ)))) :
    Function.Surjective (fun q : grading A d => pullbackSection u _ (evalForm i q)) := by
  let E : X₀.Modules ⥤ ModuleCat (X₀.ringCatSheaf.obj.obj (op ⊤)) :=
    SheafOfModules.evaluation X₀.ringCatSheaf (op ⊤)
  let ρ := fibreTwistIso red hred h d
  have hρinj : Function.Injective (E.map ρ.hom) :=
    (ConcreteCategory.bijective_of_isIso (E.mapIso ρ).hom).injective
  intro y
  obtain ⟨b₀, hb₀⟩ := (restriction_surjective_iff_polynomial i₀ d).mp hs (E.map ρ.hom y)
  obtain ⟨b, hb⟩ := homogeneous_reduce_surjective red hred d b₀
  refine ⟨b, hρinj ?_⟩
  have he : E.map ρ.hom (pullbackSection u _ (evalForm i b)) =
      evalForm i₀ (GradedRingHom.gradedAddHom (polyRed red) d b) :=
    fibreTwistIso_evalForm red hred h b
  rw [he, hb]
  exact hb₀

private theorem fibre_evalForm_eq_zero_of_reduce (hred : Function.Surjective red)
    (h : u ≫ i = i₀ ≫ modRed red) [IsClosedImmersion i₀] {d : ℕ}
    (a : grading A d) (a₀ : grading k d)
    (ha : GradedRingHom.gradedAddHom (polyRed red) d a = a₀)
    (ha₀ : (a₀ : Poly k) ∈ idealOfClosedSubscheme (grading k) i₀) :
    pullbackSection u _ (evalForm i a) = 0 := by
  let E : X₀.Modules ⥤ ModuleCat (X₀.ringCatSheaf.obj.obj (op ⊤)) :=
    SheafOfModules.evaluation X₀.ringCatSheaf (op ⊤)
  let ρ := fibreTwistIso red hred h d
  have hρinj : Function.Injective (E.map ρ.hom) :=
    (ConcreteCategory.bijective_of_isIso (E.mapIso ρ).hom).injective
  have he : E.map ρ.hom (pullbackSection u _ (evalForm i a)) =
      evalForm i₀ (GradedRingHom.gradedAddHom (polyRed red) d a) :=
    fibreTwistIso_evalForm red hred h a
  apply hρinj
  rw [he, ha]
  exact ((mem_projectiveIdeal_iff_restriction_eq_zero i₀ a₀).mp ha₀).trans
    (E.map ρ.hom).hom.map_zero.symm

end LiftForms

/-- Every degree-`d` equation of the special fibre lifts to the ideal of a flat
embedded lift over a finite principal truncation if restriction in degree
`d` is surjective on the special fibre. -/
theorem lift_homogeneous_equation_of_restriction_surjective
    {R k : Type} [CommRing R] [IsDomain R] [Field k]
    (π : R) (hπ : π ≠ 0) (n : ℕ) (hn : 0 < n)
    (red : Trunc π n →+* k) (hred : Function.Surjective red)
    (hker : RingHom.ker red = Ideal.span {truncMap π n π})
    {X X₀ : Scheme}
    (i : X ⟶ polynomialP3 (.of (Trunc π n))) [IsClosedImmersion i]
    [Flat (i ≫ projModelToSpec (Trunc π n) 3)]
    (i₀ : X₀ ⟶ polynomialP3 (.of k)) [IsClosedImmersion i₀] (u : X₀ ⟶ X)
    (hcart : IsPullback u i₀ i (modRed red)) {d : ℕ}
    (hs : Function.Surjective (pullbackGlobalSections i₀ (twistingSheaf (grading k) (d : ℤ))))
    (a₀ : grading k d) (ha₀ : (a₀ : Poly k) ∈ idealOfClosedSubscheme (grading k) i₀) :
    ∃ a : grading (Trunc π n) d,
      (a : Poly (Trunc π n)) ∈ idealOfClosedSubscheme (grading (Trunc π n)) i ∧
      GradedRingHom.gradedAddHom (polyRed red) d a = a₀ := by
  let A := Trunc π n
  let t : A := truncMap π n π
  let p := i ≫ projModelToSpec A 3
  let T : (polynomialP3 (.of A)).Modules := twistingSheaf (grading A) (d : ℤ)
  let F : X.Modules := (Scheme.Modules.pullback i).obj T
  let r := GradedRingHom.gradedAddHom (polyRed red) d
  have hbase : IsPullback (modRed red) (projModelToSpec k 3) (projModelToSpec A 3)
      (Spec.map (CommRingCat.ofHom red)) :=
    (isPullback_projModelToSpec A k 3 red).flip
  have hX : IsPullback u (i₀ ≫ projModelToSpec k 3) p (Spec.map (CommRingCat.ofHom red)) :=
    hcart.paste_vert hbase
  have : Flat p := inferInstanceAs (Flat (i ≫ projModelToSpec (Trunc π n) 3))
  have : AlgebraicGeometry.SheafOfModules.IsInvertible
      (polynomialP3 (.of A)).presheaf (polynomialP3 (.of A)).ringCatSheaf.property T :=
    algebraicGeometry_isInvertible_twistingSheaf (grading A) (adjoin_degree_one A) d
  have : Stacks.SheafOfModules.IsInvertible
      (polynomialP3 (.of A)).presheaf (polynomialP3 (.of A)).ringCatSheaf.property T :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr ‹_›
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property F :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp
      (Stacks.InvertiblePullback.isInvertible_pullback_ringCatSheaf i T)
  have ht : red t = 0 := RingHom.mem_ker.mp (hker ▸ Ideal.mem_span_singleton_self t)
  have hsub (a b : grading A d) (c : A) :
      evalForm i (a - c • b) = evalForm i a - (fibreScalarMul p F c).app ⊤ (evalForm i b) := by
    change evalFormAddHom i d (a - c • b) = _
    rw [map_sub]
    have hb : evalFormAddHom i d (c • b) = (fibreScalarMul p F c).app ⊤ (evalForm i b) := by
      change evalForm i (c • b) = _
      exact (evalForm_smul i c b).trans (fibreScalarMul_appTop p F c _).symm
    rw [hb]
    rfl
  have hstage : ∀ m, 1 ≤ m → m ≤ n → ∃ q : grading A d, r q = a₀ ∧
      FibreLocallyDivisible p F (t ^ m) (evalForm i q) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨q, hq⟩ := homogeneous_reduce_surjective red hred d a₀
      have hvan := fibre_evalForm_eq_zero_of_reduce red hred hcart.w q a₀ hq ha₀
      refine ⟨q, hq, ?_⟩
      rw [pow_one]
      exact (fibreLocallyDivisible_iff_pullback_zero red t hred hker hX F _).mpr hvan
    | succ m hm ih =>
      intro hmn
      obtain ⟨q, hq, hdiv⟩ := ih (Nat.le_of_succ_le hmn)
      obtain ⟨y, hy⟩ := exists_divided_trunc_fibre_section π hπ n m hmn red hred hker
        hX F (evalForm i q) hdiv
      obtain ⟨b, hb⟩ := fibre_evalForm_surjective red hred hcart.w d hs y
      refine ⟨q - t ^ m • b, ?_, ?_⟩
      · change GradedRingHom.gradedAddHom (polyRed red) d (q - t ^ m • b) = a₀
        rw [map_sub, homogeneous_reduce_smul, map_pow, ht,
          zero_pow (Nat.ne_of_gt hm), zero_smul, sub_zero]
        exact hq
      · rw [hsub]
        exact hy (evalForm i b) hb
  obtain ⟨q, hq, hdiv⟩ := hstage n hn le_rfl
  exact ⟨q, (mem_projectiveIdeal_iff_restriction_eq_zero i q).mpr
    ((fibreLocallyDivisible_trunc_order_iff_zero π n p F (evalForm i q)).mp hdiv), hq⟩

#print axioms lift_homogeneous_equation_of_restriction_surjective

end HartshorneC

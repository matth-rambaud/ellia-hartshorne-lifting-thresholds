module

public import HartshorneC.DivisorUniformFiniteTrivialization
public import HartshorneC.DivisorUniformNodeScalar
public import HartshorneC.DivisorUniformNodeValues
public import HartshorneC.DivisorUniformNodeResidues
public import HartshorneC.DivisorUniformBranchRestriction

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Divisors (IsEffectiveCartierDivisor invertibleSheaf)

namespace HartshorneC.BranchSheaf

universe u

/-- If every morphism of the two line bundles on the finite affine node
scheme extends, the framed pushout coefficients interpolate arbitrary values.
The node scheme is allowed to be nonreduced. -/
theorem surjective_pushoutEvaluation_of_surjective_restriction
    {X Z : Scheme.{u}} [IsAffine Z] [Finite Z] {k : Type u} [Field k]
    {p : X ⟶ Spec (.of k)} {A B M W : X.Modules} {a : A ⟶ M} {b : B ⟶ M} [Mono a] [Mono b]
    [hN : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property (pullback a b)]
    [hW : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property W]
    {ι : Type u} [Fintype ι] (j : Z ⟶ X) (z : ι → Z)
    (frames : ∀ i, FramedNode p a b (j (z i)))
    (q : ∀ i, (stalkFunctor X (j (z i))).obj W ≅
      ModuleCat.of (X.presheaf.stalk (j (z i))) (X.presheaf.stalk (j (z i))))
    (ψ : ∀ i, Z.presheaf.stalk (z i) →+* k)
    (hψ : ∀ i, (ψ i).comp (j.stalkMap (z i)).hom = (frames i).residue)
    (hres : ∀ i, Function.Surjective ((ψ i).comp (Z.presheaf.germ ⊤ (z i) trivial).hom))
    (hker : Function.Injective fun i => RingHom.ker ((ψ i).comp (Z.presheaf.germ ⊤ (z i) trivial).hom))
    (hLift : Function.Surjective (fun t : pullback a b ⟶ W => (Scheme.Modules.pullback j).map t)) :
    Function.Surjective (pushoutEvaluation (fun i => j (z i)) frames (fun i => (q i).hom)) := by
  let N := pullback a b
  let P := Scheme.Modules.pullback j
  let Nj := P.obj N
  let Wj := P.obj W
  let : SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property Nj :=
    @Stacks.InvertiblePullback.isInvertibleModule_schemeModulesPullback Z X j N hN
  let : SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property Wj :=
    @Stacks.InvertiblePullback.isInvertibleModule_schemeModulesPullback Z X j W hW
  obtain ⟨eN⟩ := nonempty_iso_unit_of_finite_affine Nj
  obtain ⟨eW⟩ := nonempty_iso_unit_of_finite_affine Wj
  let e := eN.symm ≪≫ eW
  let G (i : ι) := stalkFunctor Z (z i)
  let n (i : ι) := (frames i).comparison.leftIso
  let nj (i : ι) := pullbackStalkFrame j (z i) N (n i)
  let qj (i : ι) := pullbackStalkFrame j (z i) W (q i)
  let res (i : ι) := (ψ i).comp (Z.presheaf.germ ⊤ (z i) trivial).hom
  let w (i : ι) := ψ i (coefficientInFrame (nj i) ((G i).map e.hom) (qj i).hom)
  have hw (i : ι) : w i ≠ 0 :=
    ((isUnit_coefficientInFrame_of_isIso (nj i) ((G i).mapIso e) (qj i)).map (ψ i)).ne_zero
  intro t
  obtain ⟨r, hr⟩ := surjective_pi_ringHom_of_distinct_kernels res hres hker (fun i => t i / w i)
  obtain ⟨s, hs⟩ := hLift (globalScalarHom r e.hom)
  refine ⟨s, funext fun i => ?_⟩
  let G₀ := stalkFunctor X (j (z i))
  let v : (G i).obj Nj := (nj i).inv (1 : Z.presheaf.stalk (z i))
  change (frames i).residue (coefficientInFrame (n i) (G₀.map s) (q i).hom) = t i
  have hbase := coefficientInFrame_pullback j (z i) s (n i) (q i)
  have hc : ψ i (coefficientInFrame (nj i) ((G i).map (globalScalarHom r e.hom)) (qj i).hom) = res i r * w i := by
    change ψ i ((qj i).hom ((G i).map (globalScalarHom r e.hom) v)) =
      ψ i ((Z.presheaf.germ ⊤ (z i) trivial).hom r) * ψ i ((qj i).hom ((G i).map e.hom v))
    rw [stalk_map_global_smul_apply (z i) r e.hom v]
    change ψ i ((qj i).hom.hom ((Z.presheaf.germ ⊤ (z i) trivial).hom r • (G i).map e.hom v)) = _
    rw [map_smul, smul_eq_mul, map_mul]
  calc
    _ = ψ i ((j.stalkMap (z i)).hom (coefficientInFrame (n i) (G₀.map s) (q i).hom)) :=
      congrArg (fun f => f (coefficientInFrame (n i) (G₀.map s) (q i).hom)) (hψ i).symm
    _ = ψ i (coefficientInFrame (nj i) ((G i).map (globalScalarHom r e.hom)) (qj i).hom) := by
      refine (congrArg (ψ i) hbase.symm).trans ?_
      exact congrArg (fun u => ψ i (coefficientInFrame (nj i) ((G i).map u) (qj i).hom)) hs
    _ = res i r * w i := hc
    _ = t i := (congrArg (fun v => v * w i) (congrFun hr i)).trans (div_mul_cancel₀ _ (hw i))

/-- Restriction of the negative Cartier twist implies surjectivity of the
branch pushout evaluation. In the surface application `W` is dualizing and
`V` is the projective twist identified with it by adjunction. -/
theorem exists_surjective_pushoutEvaluation_of_negativeTwist
    {X Z : Scheme.{u}} [IsAffine Z] [Finite Z] {k : Type u} [Field k]
    {p : X ⟶ Spec (.of k)} {A B M W V : X.Modules} {a : A ⟶ M} {b : B ⟶ M} [Mono a] [Mono b]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property V]
    {ι : Type u} [Fintype ι] (j : Z ⟶ X) (z : ι → Z) (hz : Function.Injective z)
    (frames : ∀ i, FramedNode p a b (j (z i)))
    (ψ : ∀ i, Z.presheaf.stalk (z i) →+* k)
    (hψ : ∀ i, (ψ i).comp (j.stalkMap (z i)).hom = (frames i).residue)
    (D : X.IdealSheafData) [IsEffectiveCartierDivisor D]
    (e : pullback a b ≅ invertibleSheaf D) (eW : W ≅ V)
    (h : Function.Surjective (pullbackGlobalSections j (idealTensor (immersionIdeal D.subschemeι) V))) :
    ∃ (q : ∀ i, (stalkFunctor X (j (z i))).obj W ≅
        ModuleCat.of (X.presheaf.stalk (j (z i))) (X.presheaf.stalk (j (z i)))),
      Function.Surjective (pushoutEvaluation (fun i => j (z i)) frames (fun i => (q i).hom)) := by
  let : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property (invertibleSheaf D) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr
      (Stacks.Divisors.isInvertible_invertibleSheaf D)
  let : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property V :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr
      (inferInstanceAs (SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property V))
  let : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property (pullback a b) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp
      (Stacks.SheafOfModules.isInvertible_of_iso X.presheaf X.ringCatSheaf.property e.symm)
  let hW : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property W :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp
      (Stacks.SheafOfModules.isInvertible_of_iso X.presheaf X.ringCatSheaf.property eW.symm)
  let : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property W := hW
  let q (i : ι) := targetStalkIsoOfInvertible W (j (z i))
  have hr (i : ι) := (frames i).surjective_global_residue j (z i) (ψ i) (hψ i)
  exact ⟨q, @surjective_pushoutEvaluation_of_surjective_restriction X Z _ _ k _ p A B M W a b _ _ _ hW
    ι _ j z frames q ψ hψ hr (injective_global_residue_kernels z hz ψ hr)
    (surjective_pullback_branchHom_of_surjective_negativeTwist j D e eW h)⟩

end HartshorneC.BranchSheaf

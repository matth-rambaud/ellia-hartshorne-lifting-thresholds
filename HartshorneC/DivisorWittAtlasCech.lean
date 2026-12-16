module

public import HartshorneC.DivisorWittAtlasPair
public import HartshorneC.DivisorWittArtinian

/-! The carries of a chart cover yield a normal coboundary, with tangent
corrections and tangent discrepancies on all overlaps. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ReflexiveModules HartshorneC.Cech

namespace HartshorneC.WittCurve

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2] {X Y : Scheme.{u}}
  {i : X ⟶ Y} {j : X ⟶ wittProjectiveSpace k} {M : Y.Modules}
  [IsImmersion j] [Smooth (j ≫ wittProjectiveStructure k)]

local notation "p" => j ≫ wittProjectiveStructure k
local notation "Ω" => Scheme.Hom.relativeDifferentials p
local notation "L" => coordinateLine j
local notation "𝒯" => normalSequence j (wittProjectiveStructure k)

omit [PerfectRing k 2] in
theorem charTwo_of_nonempty_open (q : X ⟶ Spec (.of k)) (W : X.Opens) (hW : W ≠ ⊥) : CharP Γ(X, W) 2 := by
  have hn : (W : Set X).Nonempty := by
    by_contra he
    exact hW (SetLike.coe_injective (Set.not_nonempty_iff_eq_empty.mp he))
  obtain ⟨x, hx⟩ := hn
  let : Nontrivial Γ(X, W) := (X.presheaf.germ W x hx).hom.domain_nontrivial
  let : Algebra k Γ(X, W) := parameterChartAlgebra q W
  exact charP_of_injective_ringHom (algebraMap k Γ(X, W)).injective 2

variable {red : M ⟶ (Scheme.Modules.pushforward i).obj (coordinateLine j)}
  {J : Type u} {U : J → Y.Opens} (B : ∀ a, ParameterChartLift (k := k) (X := X) (Y := Y) (i := i) (j := j) (M := M) red (U a))
  (Q : ∀ a, (B a).Squares)

local notation "V₀" => fun a => i ⁻¹ᵁ U a
local notation "dV" => fun a => (Scheme.Hom.universalRelativeDerivation p).d
  ((B a).parameter Polynomial.X)

omit [IsImmersion j] [Smooth (j ≫ wittProjectiveStructure k)] in
private theorem exists_chart_divided_cocycles
    {g : Y ⟶ Spec (.of (FirstWitt k))} [Flat g]
    (hp : IsPullback i p g (Spec.map (CommRingCat.ofHom (wittTwoReduction k))))
    (hPair : ∀ a b, IsAffineOpen (U a ⊓ U b))
    (hTriple : ∀ a b c, IsAffineOpen (U a ⊓ U b ⊓ U c)) :
    ∃ d : Fin 4 → ∀ a b, Γ(M, U a ⊓ U b),
      (∀ l a b, diff U (fun c => (Q c).section l) a b = (2 : ℕ) • d l a b) ∧
        ∀ l, Cocycle V₀ L (fun a b => fiberSection red (U a ⊓ U b) (d l a b)) := by
  have hcompat (l : Fin 4) (a b : J) : diff V₀
      (fun c => fiberSection red (U c) ((Q c).section l)) a b = 0 := by
    change restrictSection inf_le_left (fiberSection red (U a) ((Q a).section l)) -
      restrictSection inf_le_right (fiberSection red (U b) ((Q b).section l)) = 0
    rw [(Q a).reduce_section, (Q b).reduce_section, restrictSection_comp, restrictSection_comp]
    exact sub_self _
  have hF (a : J) (W : Y.Opens) (_ : IsAffineOpen W) (ha : W ≤ U a) :
      ∃ e : Γ(M, W), Function.Bijective (fun x : Γ(Y, W) => x • e) ∧
        Function.Bijective (fun x : Γ(X, i ⁻¹ᵁ W) => x • fiberSection red W e) := by
    exact ⟨restrictSection ha (B a).frame, (B a).frame_bijective W ha,
      (B a).reduced_frame_bijective W ha⟩
  choose d hd hc using fun l : Fin 4 => exists_divided_difference_cocycle_of_witt_lift (U := U) hp
    red (fun a => (Q a).section l) (hcompat l) hF hPair hTriple
  exact ⟨d, hd, hc⟩

private def atlasTangentDiscrepancy (d : Fin 4 → ∀ a b, Γ(M, U a ⊓ U b))
    (a b : J) : (sections (V₀ a ⊓ V₀ b)).obj (𝒯).X₂ :=
  ∑ l : Fin 4, (coordinateTangentProjection j l).app (i ⁻¹ᵁ (U a ⊓ U b))
    (fiberSection red (U a ⊓ U b) (d l a b))

omit [CharP k 2] [PerfectRing k 2] in
private theorem atlasTangentDiscrepancy_cocycle (d : Fin 4 → ∀ a b, Γ(M, U a ⊓ U b))
    (hc : ∀ l, Cocycle V₀ L (fun a b => fiberSection red (U a ⊓ U b) (d l a b))) :
    Cocycle V₀ (𝒯).X₂ (atlasTangentDiscrepancy (red := red) (j := j) d) := by
  have hc' (l : Fin 4) : Cocycle V₀ (𝒯).X₂ (mapCocycle (V := V₀) (coordinateTangentProjection j l)
      (fun a b => fiberSection red (U a ⊓ U b) (d l a b))) :=
    cocycle_map _ (hc l)
  have hres {W S : X.Opens} (h : W ≤ S) (f : Fin 4 → Γ((𝒯).X₂, S)) :
      (res h).app (𝒯).X₂ (∑ l, f l) = ∑ l, (res h).app (𝒯).X₂ (f l) :=
    map_sum ((res h).app (𝒯).X₂).hom f Finset.univ
  intro a b c
  simp only [atlasTangentDiscrepancy, hres, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  exact hc' l a b c

omit [CharP k 2] [PerfectRing k 2] in
private theorem mapCocycle_atlasTangentDiscrepancy (d : Fin 4 → ∀ a b, Γ(M, U a ⊓ U b))
    (a b : J) :
    mapCocycle (V := V₀) (𝒯).g (atlasTangentDiscrepancy (red := red) (j := j) d) a b =
      ∑ l : Fin 4, (coordinateNormalProjection j l).app (i ⁻¹ᵁ (U a ⊓ U b))
        (fiberSection red (U a ⊓ U b) (d l a b)) := by
  change (𝒯).g.app (i ⁻¹ᵁ (U a ⊓ U b))
    (∑ l : Fin 4, (coordinateTangentProjection j l).app (i ⁻¹ᵁ (U a ⊓ U b))
      (fiberSection red (U a ⊓ U b) (d l a b))) = _
  rw [map_sum]
  rfl

private theorem exists_atlas_normal_correction [Nonempty X] [IsProper p] [SmoothOfRelativeDimension 1 p]
    {g : Y ⟶ Spec (.of (FirstWitt k))} [Flat g]
    (hp : IsPullback i p g (Spec.map (CommRingCat.ofHom (wittTwoReduction k))))
    (hcover : ⊤ ≤ iSup V₀) (hPair : ∀ a b, IsAffineOpen (U a ⊓ U b))
    (hPair₀ : ∀ a b, IsAffineOpen (i ⁻¹ᵁ (U a ⊓ U b)))
    (d : Fin 4 → ∀ a b, Γ(M, U a ⊓ U b))
    (hd : ∀ l a b, diff U (fun c => (Q c).section l) a b = (2 : ℕ) • d l a b)
    (hq : Cocycle V₀ (𝒯).X₂ (atlasTangentDiscrepancy (red := red) (j := j) d)) :
    ∃ n : ∀ a, (sections (V₀ a)).obj (𝒯).X₃, ∀ a b,
      diff (M := (𝒯).X₃) V₀ n a b = mapCocycle (V := V₀) (𝒯).g (atlasTangentDiscrepancy (red := red) (j := j) d) a b := by
  let : GeometricallyReduced p := geometricallyReduced_of_smooth p
  let : AlgebraicGeometry.IsReduced X :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian p
  let : (𝒯).X₃.IsQuasicoherent := normalSequence_last_isQuasicoherent j _
  choose E hE hs using fun a b => chartRestriction_frame_and_squares (B a)
    (inf_le_left : U a ⊓ U b ≤ U a) (hPair₀ a b) (Q a)
  choose E' hE' hs' using fun a b => chartRestriction_frame_and_squares (B b)
    (inf_le_right : U a ⊓ U b ≤ U b) (hPair₀ a b) (Q b)
  let jac (a b : J) : Γ(X, V₀ a ⊓ V₀ b) := differentialCoefficient p (E a b)
    ((i.app (U a ⊓ U b)).hom (restrictFunction inf_le_right (Q b).parameter))
  have hjac (a b : J) : restrictSection (inf_le_right : V₀ a ⊓ V₀ b ≤ V₀ b) (dV b) =
      jac a b • restrictSection (inf_le_left : V₀ a ⊓ V₀ b ≤ V₀ a) (dV a) :=
    overlap_differentialFrame_transition (B a) (B b) (E a b) (Q a) (Q b) (hE a b)
  refine exists_correction_of_projected_witt_carries (V := V₀) p hcover (coordinateNormalProjection j) _
    (cocycle_map (𝒯).g hq) (fun a => fiberSection red (U a) (B a).frame) dV jac hjac ?_
  intro t
  have hex (a : J) :
      let D := differentialCoefficient p (B a).differential
      ∃ ρ A : Γ(X, V₀ a),
        ComplementaryMinors (B a).coordinateRow (dRow D (B a).coordinateRow)
          ((B a).testRow t) (dRow D ((B a).testRow t)) ρ ∧
        quadratic (B a).coordinateRow ((B a).testRow t) ρ = A ^ 2 +
          (B a).parameter Polynomial.X *
            (rootContraction ((B a).testRow t) ((i.app (U a)).hom ∘ (Q a).a)
              ((i.app (U a)).hom ∘ (Q a).b)) ^ 2 := by
    let : CharP Γ(X, i ⁻¹ᵁ U a) 2 := charTwo_of_nonempty_open p (i ⁻¹ᵁ U a) (B a).fibre_ne_bot
    exact (B a).exists_primitive (Q a) t
  choose ρ A hρ hA using hex
  refine ⟨A, fun a b hab => ?_⟩
  let W := U a ⊓ U b
  let W₀ := i ⁻¹ᵁ W
  let : CharP Γ(X, W₀) 2 := charTwo_of_nonempty_open p W₀ hab
  obtain ⟨lam, hu, hlam⟩ := exists_overlap_frame_transition (B a) (B b)
  have hred := exact_reduction_on_affine_witt_fibre hp W (hPair a b)
  choose coeff hcoeff using fun l => ((B a).frame_bijective W inf_le_left).surjective (d l a b)
  have hdiff (l : Fin 4) : restrictSection inf_le_left ((Q a).section l) -
      restrictSection inf_le_right ((Q b).section l) =
        (2 : ℕ) • (coeff l • restrictSection (inf_le_left : W ≤ U a) (B a).frame) := by
    exact (hd l a b).trans (congrArg ((2 : ℕ) • ·) (hcoeff l).symm)
  obtain ⟨O, hOg, hOd⟩ := exists_actualOverlap (B a) (B b) lam hlam (E a b) (E' a b)
    (Q a) (Q b) (hE a b) (hE' a b) (hs a b) hred.1 hred.2 hu t
    (ρ a) (A a) (ρ b) (A b) (hρ a) (hρ b) (hA a) (hA b) coeff hdiff
  refine ⟨O, ?_, ?_⟩
  · let ℓ : Γ(L, W₀) := restrictSection (i.preimage_mono (inf_le_left : W ≤ U a))
        (fiberSection red (U a) (B a).frame)
    have hsum : (∑ l : Fin 4, (coordinateNormalProjection j l).app W₀ (fiberSection red W (d l a b))) =
        projectedDiscrepancy (coordinateNormalProjection j) ℓ ((i.app W).hom ∘ coeff) := by
      unfold projectedDiscrepancy
      apply Finset.sum_congr rfl
      intro l _
      have hdiv : fiberSection red W (d l a b) = (i.app W (coeff l)) • ℓ :=
        (congrArg (fiberSection red W) (hcoeff l).symm).trans
          ((fiberSection_smul red W _ _).trans
            (congrArg ((i.app W (coeff l)) • ·) (fiberSection_restrict red inf_le_left (B a).frame)))
      exact congrArg ((coordinateNormalProjection j l).app W₀) hdiv
    exact (mapCocycle_atlasTangentDiscrepancy (red := red) (j := j) d a b).trans
      (hsum.trans (congrArg (projectedDiscrepancy (coordinateNormalProjection j) ℓ) hOd.symm))
  · intro l
    rw [hOg]
    let hL : W ≤ U a := inf_le_left
    let hL₀ : W₀ ≤ i ⁻¹ᵁ U a := i.preimage_mono hL
    have hdz : (Scheme.Hom.universalRelativeDerivation p).d
        (restrictFunction hL₀ ((B a).parameter Polynomial.X)) = restrictSection hL₀ (dV a) :=
      (Scheme.Hom.universalRelativeDerivation p).d_map (homOfLE hL₀).op _
    exact ((congrArg ((coordinateNormalProjection j l ≫ t).app W₀)
      (fiberSection_restrict red hL (B a).frame)).symm.trans
        (chartRestriction_test_spec (B a) hL t l)).trans
          (congrArg (restrictFunction hL₀ ((B a).testRow t l) • ·) hdz)

/-- The ambient tangent corrections and the tangent discrepancies to
which the corrected rows give rise. -/
theorem exists_atlas_tangent_correction [Nonempty X] [IsProper p] [SmoothOfRelativeDimension 1 p]
    {g : Y ⟶ Spec (.of (FirstWitt k))} [Flat g]
    (hp : IsPullback i p g (Spec.map (CommRingCat.ofHom (wittTwoReduction k))))
    (hcover : ⊤ ≤ iSup V₀) (hPair : ∀ a b, IsAffineOpen (U a ⊓ U b))
    (hPair₀ : ∀ a b, IsAffineOpen (i ⁻¹ᵁ (U a ⊓ U b)))
    (hTriple : ∀ a b c, IsAffineOpen (U a ⊓ U b ⊓ U c)) :
    ∃ (d : Fin 4 → ∀ a b, Γ(M, U a ⊓ U b))
      (s : ∀ a, Γ((𝒯).X₂, i ⁻¹ᵁ U a)) (τ : ∀ a b, Γ((𝒯).X₁, i ⁻¹ᵁ (U a ⊓ U b))),
      (∀ l a b, diff U (fun c => (Q c).section l) a b = (2 : ℕ) • d l a b) ∧
      ∀ a b, (𝒯).f.app (i ⁻¹ᵁ (U a ⊓ U b)) (τ a b) =
        (∑ l : Fin 4, (coordinateTangentProjection j l).app (i ⁻¹ᵁ (U a ⊓ U b))
          (fiberSection red (U a ⊓ U b) (d l a b)) : Γ((𝒯).X₂, i ⁻¹ᵁ (U a ⊓ U b))) -
          (restrictSection (M := (𝒯).X₂) (i.preimage_mono inf_le_left) (s a) -
            restrictSection (M := (𝒯).X₂) (i.preimage_mono inf_le_right) (s b)) := by
  let : (𝒯).X₂.IsQuasicoherent := normalSequence_middle_isQuasicoherent j _
  let : (𝒯).X₃.IsQuasicoherent := normalSequence_last_isQuasicoherent j _
  obtain ⟨d, hd, hc⟩ := exists_chart_divided_cocycles B Q hp hPair hTriple
  have hq := atlasTangentDiscrepancy_cocycle (red := red) (j := j) d hc
  obtain ⟨n, hn⟩ := exists_atlas_normal_correction B Q hp hcover hPair hPair₀ d hd hq
  obtain ⟨s, τ, _, _, hτ⟩ := exists_kernel_cocycle_of_quotient_coboundary
    (normalSequence_shortExact j _) (fun a => (B a).isAffineOpen_fibre)
    (atlasTangentDiscrepancy (red := red) (j := j) d) hq n hn
  exact ⟨d, s, τ, hd, fun a b => hτ a b⟩

#print axioms exists_atlas_tangent_correction

end HartshorneC.WittCurve

module

public import HartshorneC.PinchLineIntersectionCartier

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Divisors Stacks.ProjectiveCohomology

namespace HartshorneC

/-- The pullback of two maps into a subscheme agrees with their pullback
as maps into its ambient scheme. -/
private theorem isPullback_comp_mono {W X Y S T : Scheme} {a : W ⟶ X} {b : W ⟶ Y}
    {l : X ⟶ S} {r : Y ⟶ S} (g : S ⟶ T) [Mono g] (h : IsPullback a b l r) :
    IsPullback a b (l ≫ g) (r ≫ g) := by
  have hw : a ≫ (l ≫ g) = b ≫ (r ≫ g) := by rw [← Category.assoc, h.w, Category.assoc]
  have he (V : Scheme) (c : V ⟶ X) (d : V ⟶ Y)
      (hc : c ≫ (l ≫ g) = d ≫ (r ≫ g)) : c ≫ l = d ≫ r := by
    apply (cancel_mono g).mp
    simpa only [Category.assoc] using hc
  refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk _
    (fun s => h.lift s.fst s.snd (he _ _ _ s.condition)) ?_ ?_ ?_)
  · intro s
    simp
  · intro s
    simp
  · intro s m hm₁ hm₂
    apply h.hom_ext <;> simpa

/-- If two lifted lines lie in a common subscheme and one branch is
Cartier there, a reduced rational crossing on the special fibre lifts to
a common section. The special point on the first line is Cartier. -/
theorem ProjectiveLineLift.hasCommonSection_of_Cartier_crossing
    {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    {π : R} (hπ : Irreducible π) {n : ℕ} (hn : 0 < n) {ρ : R →+* K}
    (hρ : Function.Surjective ρ) (hr : ρ π = 0)
    {L M : LineFrame K} (P : ProjectiveLineLift (truncRed ρ hr hn) L)
    (Q : ProjectiveLineLift (truncRed ρ hr hn) M)
    {S : Scheme} (g : S ⟶ polynomialP3 (.of (Trunc π n))) [Mono g]
    (l : P.scheme ⟶ S) (r : Q.scheme ⟶ S) [IsClosedImmersion r]
    (hl : l ≫ g = P.inclusion) (hri : r ≫ g = Q.inclusion)
    (hCartierRight : IsEffectiveCartierDivisor r.ker)
    (a₀ b₀ : Spec (.of K) ⟶ polynomialP1 (.of K))
    (h₀ : IsPullback a₀ b₀ P.minor.embedding Q.minor.embedding)
    (h₀base : a₀ ≫ P.minor.embedding ≫ projModelToSpec K 3 = 𝟙 _)
    (hCartierPoint : IsEffectiveCartierDivisor a₀.ker) : P.HasCommonSection Q := by
  let A := Trunc π n
  let red := truncRed ρ hr hn
  let p := P.inclusion ≫ projModelToSpec A 3
  let q := Q.inclusion ≫ projModelToSpec A 3
  let zL := pullback.fst l r
  let zR := pullback.snd l r
  have hZ : IsPullback zL zR l r := IsPullback.of_hasPullback l r
  have hA := isPullback_comp_mono g hZ
  rw [hl, hri] at hA
  have hL : IsPullback P.fibreInclusion (P.minor.embedding ≫ projModelToSpec K 3) p
      (Spec.map (CommRingCat.ofHom red)) :=
    P.fibre.paste_vert (isPullback_projModelToSpec A K 3 red).flip
  have h₀w : (a₀ ≫ P.fibreInclusion) ≫ P.inclusion =
      (b₀ ≫ Q.fibreInclusion) ≫ Q.inclusion := by
    rw [Category.assoc, P.fibre.w, ← Category.assoc, h₀.w, Category.assoc, ← Q.fibre.w, Category.assoc]
  let u := hA.lift _ _ h₀w
  have huL : u ≫ zL = a₀ ≫ P.fibreInclusion := hA.lift_fst _ _ _
  have huR : u ≫ zR = b₀ ≫ Q.fibreInclusion := hA.lift_snd _ _ _
  have hsmall := h₀.flip.paste_horiz Q.fibre
  rw [← P.fibre.w, ← huR] at hsmall
  have hF : IsPullback u a₀ zL P.fibreInclusion := IsPullback.of_right hsmall huL hA.flip
  have hbase := hF.paste_vert hL
  rw [h₀base] at hbase
  have hk : zL.ker = r.ker.comap l := cartier_ker_eq_comap hZ
  have hlp : IsLocallyPrincipal r.ker := by
    intro x
    obtain ⟨U, hU, hxU, a, _, he⟩ :=
      exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor _ hCartierRight x
    exact ⟨⟨U, hU⟩, hxU, ⟨a, he⟩⟩
  have hs : Function.Surjective red := truncRed_surjective hρ hr hn
  have hnil : RingHom.ker red ≤ nilradical A := by
    rw [truncRed_ker hρ hπ hr hn, Ideal.span_singleton_le_iff_mem, mem_nilradical]
    exact ⟨n, by simpa only [Algebra.algebraMap_self_apply] using
      trunc_parameter_pow_eq_zero (B := Trunc π n) π n⟩
  have := subsingleton_spec_of_surjective_of_le_nilradical red hs hnil
  have : LocallyOfFiniteType p := by
    change LocallyOfFiniteType (P.inclusion ≫ projModelToSpec A 3)
    infer_instance
  have : LocallyOfFinitePresentation p :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hcart : IsEffectiveCartierDivisor (zL.ker.comap P.fibreInclusion) :=
    cartier_ker_eq_comap hF.flip ▸ hCartierPoint
  have hrel := isRelativeEffectiveCartierDivisor_of_isLocallyPrincipal_of_fibres p zL.ker
    (hk.symm ▸ isLocallyPrincipal_comap l r.ker hlp)
    (cartier_on_allFibres_of_cartier_specialFibre red hs hL zL.ker hcart)
  have : Flat (zL.ker.subschemeι ≫ p) := hrel.2
  have : Flat (zL ≫ p) := by
    rw [← zL.toImage_imageι, Category.assoc]
    infer_instance
  have := isIso_of_flat_rational_specialFibre hπ hn hρ hr (zL ≫ p) u hbase
  refine ⟨inv (zL ≫ p) ≫ (zL ≫ P.inclusion), inv (zL ≫ p) ≫ zL,
    inv (zL ≫ p) ≫ zR, ?_, Category.assoc .., ?_⟩
  · change (inv (zL ≫ p) ≫ (zL ≫ P.inclusion)) ≫ projModelToSpec A 3 = 𝟙 _
    rw [Category.assoc, Category.assoc]
    exact IsIso.inv_hom_id _
  · rw [Category.assoc, hA.w]

#print axioms ProjectiveLineLift.hasCommonSection_of_Cartier_crossing

end HartshorneC

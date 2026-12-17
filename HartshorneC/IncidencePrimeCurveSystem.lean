module

public import StacksFrontier.AlgebraicGeometry.ImmersionEvaluationSurjective.Basic
public import HartshorneC.IncidencePrimeCurveChartRank
public import HartshorneC.IncidencePrimeCurveBlend
public import HartshorneC.FullPrimeCurveDifferentialFrames
public import HartshorneC.FullPrimeCurveVanishingWeight
public import HartshorneC.FullPrimeCurveWeights

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Set TopologicalSpace IsLocalRing
open HartshorneC.Full Stacks.Ample Stacks.Divisors

namespace HartshorneC.PrimeCurveTwist

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
attribute [local instance] Stacks.TensorSectionNonvanishing.isInvertibleModule_tensorObj

theorem hasJetCoordinates_of_smooth {X Y : Scheme} (f : X ⟶ Y)
    [SmoothOfRelativeDimension 2 f] : HasJetCoordinates f := by
  intro W x hx
  obtain ⟨U, hU, hUW, _, ⟨D⟩⟩ := Full.exists_differentialFrame f W hx
  refine ⟨U, hU, hUW, ⟨D.jetEquiv,
    fun a => Fin.cons a (fun j => D.basis.repr (f.universalRelativeDerivation.d a) j), ?_⟩⟩
  intro a y
  rw [D.jetEquiv_relativeJet_germ]
  funext j
  cases j using Fin.cases <;> rfl

variable {p : ℕ} [Fact p.Prime] {d : ℕ} (q : grading (ZMod p) d)

abbrev Hyperplane := embeddedTwist (projectiveHypersurfaceι q) 1

variable (M : (projectiveHypersurface q).Modules)
variable [IsInvertibleModule (projectiveHypersurface q) M]

theorem charP_hypersurface_stalk (x : projectiveHypersurface q) :
    CharP ((projectiveHypersurface q).presheaf.stalk x) p := by
  let e : ZMod p →+* (projectiveHypersurface q).presheaf.stalk x :=
    Stacks.ImmersionEvaluationSurjective.baseGerm (surfaceMap q) x
  constructor
  intro n
  rw [← map_natCast e, ← map_zero e, (RingHom.injective e).eq_iff, CharP.cast_eq_zero_iff]

theorem eventually_value_interpolation (T : Finset (projectiveHypersurface q))
    (hT : ∀ x ∈ T, IsClosed ({x} : Set (projectiveHypersurface q))) :
    ∃ B, ∀ n ≥ B, ∀ c : (x : projectiveHypersurface q) →
        ResidueField ((projectiveHypersurface q).presheaf.stalk x),
      ∃ s : Γ(WeightModule (Hyperplane q) n, ⊤), ∀ x ∈ T,
        JetChart.chosenValue (M := M) s x = c x := by
  obtain ⟨B, hB⟩ := Full.exists_interpolate_values_embeddedTwist q T hT
  refine ⟨B, fun n hn c => ?_⟩
  let e := weightModule_iso_embeddedTwist (projectiveHypersurfaceι q) n
  let C (x : T) := JetChart.choose (M := M) (H := Hyperplane q) x.val
  let m (x : T) := (WeightModule (Hyperplane q) n).presheaf.germ (C x).val.openSet x.val
    (C x).property (((C x).val.ample.weight n).generator)
  let b (x : T) : IsStalkBasis _ x.val (m x) :=
    ((C x).val.ample.weight n).basis ⟨x.val, (C x).property⟩
  obtain ⟨s', hs'⟩ := hB n hn (fun x => Stacks.ModuleStalk.equivOfIso e x.val (m x))
    (fun x => Frame.isStalkBasis_iso e (b x)) (fun x => c x.val)
  let s := e.inv.app ⊤ s'
  refine ⟨s, fun x hx => ?_⟩
  let y : T := ⟨x, hx⟩
  change IsLocalRing.residue _ (((projectiveHypersurface q).presheaf.germ (C y).val.openSet x
    (C y).property).hom ((C y).val.ample.weightEquation s)) = c x
  rw [(C y).val.weight_germ_eq_coord ⟨x, (C y).property⟩ s, ← Frame.stalkCoord_iso e (b y),
    show e.hom.app ⊤ s = s' from Frame.iso_app_hom_inv e s']
  exact hs' y

theorem eventually_jet_interpolation (E : HasJetCoordinates (surfaceMap q))
    (T : Finset (projectiveHypersurface q))
    (hT : ∀ x ∈ T, IsClosed ({x} : Set (projectiveHypersurface q))) :
    ∃ B, ∀ n ≥ B, ∀ c : (x : projectiveHypersurface q) →
        Fin 3 → ResidueField ((projectiveHypersurface q).presheaf.stalk x),
      ∃ s : Γ(FormModule (Hyperplane q) M (n * p), ⊤), ∀ x ∈ T,
        JetCoordinates.jetAt E s x = c x := by
  obtain ⟨B, hB⟩ := Full.exists_interpolate_firstJets_positiveCartierClass q M T hT
  refine ⟨B, fun n hn c => ?_⟩
  have hp := (Fact.out : p.Prime).pos
  let e := formModule_iso_embeddedTwist (projectiveHypersurfaceι q) M (n * p)
  let C (x : T) := JetChart.choose (M := M) (H := Hyperplane q) x.val
  let m (x : T) := (FormModule (Hyperplane q) M (n * p)).presheaf.germ (C x).val.openSet x.val
    (C x).property (((C x).val.fixed.form (C x).val.ample (n * p)).generator)
  let b (x : T) : IsStalkBasis _ x.val (m x) :=
    ((C x).val.fixed.form (C x).val.ample (n * p)).basis ⟨x.val, (C x).property⟩
  obtain ⟨s', hs'⟩ := hB (n * p) (hn.trans (Nat.le_mul_of_pos_right n hp))
    (fun x => Stacks.ModuleStalk.equivOfIso e x.val (m x))
    (fun x => Frame.isStalkBasis_iso e (b x))
    (fun x => (JetCoordinates.chooseAt E x.val).symm (c x.val))
  let s := e.inv.app ⊤ s'
  refine ⟨s, fun x hx => ?_⟩
  let y : T := ⟨x, hx⟩
  change JetCoordinates.chooseAt E x ((C y).val.jet (surfaceMap q) ⟨x, (C y).property⟩ s) = c x
  unfold JetChart.jet
  rw [(C y).val.form_germ_eq_coord, ← Frame.stalkCoord_iso e (b y),
    show e.hom.app ⊤ s = s' from Frame.iso_app_hom_inv e s', hs' y, LinearEquiv.apply_symm_apply]

theorem exists_vanishing_weight (D : Set (projectiveHypersurface q))
    (hD : IsClosed D) (hne : D ≠ univ) :
    ∃ (d : ℕ) (s : Γ(WeightModule (Hyperplane q) d, ⊤)),
      0 < d ∧ (∀ x ∈ D, JetChart.chosenValue (M := M) s x = 0) ∧
      ∃ x, JetChart.chosenValue (M := M) s x ≠ 0 := by
  obtain ⟨x, hx⟩ := Set.nonempty_compl.mpr hne
  obtain ⟨n, s', hn, hxs, hs⟩ := Full.exists_positive_embeddedTwist_vanishing_on q hD hx
  let e := weightModule_iso_embeddedTwist (projectiveHypersurfaceι q) n
  let s := e.inv.app ⊤ s'
  have he (y : projectiveHypersurface q) : JetChart.chosenValue (M := M) s y ≠ 0 ↔
      y ∈ nonvanishingLocus (embeddedTwist (projectiveHypersurfaceι q) n) s' := by
    rw [JetChart.chosenValue_ne_zero_iff_nonvanishing]
    change y ∈ nonvanishingLocus _ (e.symm.hom.app ⊤ s') ↔ y ∈ nonvanishingLocus _ s'
    rw [nonvanishingLocus_congr e.symm s']
  exact ⟨n, s, hn, fun y hy => by
    by_contra he'
    exact hs ((he y).mp he') hy, x, (he x).mpr hxs⟩

omit [Fact p.Prime] in
theorem jetAt_add (E : HasJetCoordinates (surfaceMap q)) {n : ℕ}
    (s t : Γ(FormModule (Hyperplane q) M (n * p), ⊤)) (x : projectiveHypersurface q) :
    JetCoordinates.jetAt (p := p) (d := n) E (s + t) x =
      JetCoordinates.jetAt (p := p) (d := n) E s x + JetCoordinates.jetAt (p := p) (d := n) E t x := by
  let C := JetChart.choose (M := M) (H := Hyperplane q) x
  let y : C.val.openSet := ⟨x, C.property⟩
  let e := JetCoordinates.chooseAt E x
  change e (C.val.jet (surfaceMap q) y (s + t)) =
    e (C.val.jet (surfaceMap q) y s) + e (C.val.jet (surfaceMap q) y t)
  rw [C.val.jet_add (surfaceMap q) y s t, map_add]

omit [Fact p.Prime] in
/-- Multiply a form by a weight to the characteristic power and express the
result using the sum of the two indices. -/
def powSmulForm {n w : ℕ} (a : Γ(WeightModule (Hyperplane q) w, ⊤))
    (s : Γ(FormModule (Hyperplane q) M (n * p), ⊤)) :
    Γ(FormModule (Hyperplane q) M ((n + w) * p), ⊤) :=
  (Nat.add_mul n w p).symm ▸ smulForm (Hyperplane q) M s (powWeight (Hyperplane q) a p)

theorem jetAt_powSmulForm (E : HasJetCoordinates (surfaceMap q)) {n w : ℕ}
    (a : Γ(WeightModule (Hyperplane q) w, ⊤))
    (s : Γ(FormModule (Hyperplane q) M (n * p), ⊤)) (x : projectiveHypersurface q) :
    JetCoordinates.jetAt (p := p) (d := n + w) E (powSmulForm q M a s) x =
      JetChart.chosenValue (M := M) a x ^ p • JetCoordinates.jetAt (p := p) (d := n) E s x := by
  let C := JetChart.choose (M := M) (H := Hyperplane q) x
  let y : C.val.openSet := ⟨x, C.property⟩
  let e := JetCoordinates.chooseAt E x
  let _ := charP_hypersurface_stalk q x
  have he (i j : ℕ) (h : i = j) (t : Γ(FormModule (Hyperplane q) M i, ⊤)) :
      C.val.jet (surfaceMap q) y (h ▸ t : Γ(FormModule (Hyperplane q) M j, ⊤)) =
        C.val.jet (surfaceMap q) y t := by subst j; rfl
  change e (C.val.jet (surfaceMap q) y (powSmulForm q M a s)) =
    C.val.value y a ^ p • e (C.val.jet (surfaceMap q) y s)
  rw [powSmulForm, he, C.val.jet_powSmul (surfaceMap q) y a s, map_smul]

/-- The first-jet system obtained from a prime-field hypersurface. -/
def jetSystem (E : HasJetCoordinates (surfaceMap q)) :
    PrimeCurveJetSystem p (projectiveHypersurface q)
      (fun x => ResidueField ((projectiveHypersurface q).presheaf.stalk x)) where
  Weight d := Γ(WeightModule (Hyperplane q) d, ⊤)
  Form d := Γ(FormModule (Hyperplane q) M (d * p), ⊤)
  value := JetChart.chosenValue (M := M)
  jet := fun {n} => JetCoordinates.jetAt (p := p) (d := n) E
  weightPow := powWeight (Hyperplane q)
  value_weightPow := fun {_} a e x =>
    (JetChart.choose (M := M) (H := Hyperplane q) x).val.value_pow _ a e
  formAdd := fun {n} (s t : Γ(FormModule (Hyperplane q) M (n * p), ⊤)) => s + t
  jet_formAdd := jetAt_add q M E
  powSmul := powSmulForm q M
  jet_powSmul := jetAt_powSmulForm q M E
  valueInterpolation := eventually_value_interpolation q M
  jetInterpolation := eventually_jet_interpolation q M E
  vanishingWeight := exists_vanishing_weight q M
  closedWeight := by
    intro d s
    have he : {x | JetChart.chosenValue (M := M) s x = 0} =
        (nonvanishingLocus (WeightModule (Hyperplane q) d) s)ᶜ := by
      ext x
      simpa only [Set.mem_ofPred_eq, Set.mem_compl_iff, ne_eq, not_not] using
        not_congr (JetChart.chosenValue_ne_zero_iff_nonvanishing (M := M) s x)
    rw [he]
    exact (Stacks.NonvanishingOpen.isOpen_nonvanishingLocus _ _ s).isClosed_compl
  closedJet := JetCoordinates.isClosed_jetZero E (charP_hypersurface_stalk q)
  closedPair := JetCoordinates.isClosed_jetBadPair E (charP_hypersurface_stalk q)
  closedTriple := JetCoordinates.isClosed_jetBadTriple E (charP_hypersurface_stalk q)

end HartshorneC.PrimeCurveTwist

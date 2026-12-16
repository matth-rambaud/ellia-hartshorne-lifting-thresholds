module

public import StacksFrontier.AlgebraicGeometry.Picard.AbelMapDivisorLift

/-!
# Affine-base lifting of divisor sections

Fibrewise vanishing of the first cohomology makes sections of an invertible module lift across a
surjective base change. Given a divisor on the reduction, this applies to its canonical section.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Divisors (divisorSheaf divisorSheafGlobalSection IsEffectiveCartierDivisor)
open Stacks.FibreCohomology (fibreCohomology)

namespace HartshorneC.IncidenceAbel

universe u

variable {A A₀ : Type u} [CommRing A] [CommRing A₀] [hNoeth : IsNoetherianRing A]
variable {Y Y₀ : Scheme.{u}} (φ : A →+* A₀) (hφ : Function.Surjective φ)
  (f : Y ⟶ Spec (.of A)) (f₀ : Y₀ ⟶ Spec (.of A₀)) (g : Y₀ ⟶ Y)
  (hsq : IsPullback g f₀ f (Spec.map (CommRingCat.ofHom φ))) [hProper : IsProper f] [hFlat : Flat f]
  (U : Stacks.TwoAffineCech.Cover.{u} → Y.Opens)
  (hU : (⊤ : Y.Opens) = ⨆ i, U i) (hUaff : ∀ i, IsAffineOpen (U i))
  (L : Y.Modules) [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L]
  (hH1 : ∀ x : Spec (.of A), Module.finrank ((Spec (.of A)).residueField x)
    (fibreCohomology f L x 1) = 0)

include hNoeth hProper hFlat hφ hsq hU hUaff hH1

/-- Sections of a fibrewise acyclic invertible module lift over a surjective affine base change. -/
theorem surjective_pullbackGlobalSections_of_fibreH1 :
    Function.Surjective (pullbackGlobalSections g L) := by
  have : Stacks.Ample.IsInvertibleModule Y L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry Y.presheaf
      (structureSheafRing Y.toRingedSpace).property L).2 ‹_›
  have : L.IsQuasicoherent := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L
  exact Stacks.AbelMap.exists_pullbackGlobalSections_eq φ f f₀ g hsq U L hU hUaff hφ
    (Stacks.AbelMap.surjective_cechD_of_fibres' f U hU hUaff L hH1)

/-- The canonical section of the special-fibre divisor lifts, with the expected zero scheme on
that fibre. -/
theorem exists_canonicalSection_lift (D₀ : Y₀.IdealSheafData) [IsEffectiveCartierDivisor D₀]
    (e : divisorSheaf D₀ ≅ (Scheme.Modules.pullback g).obj L) :
    ∃ s : Γ(L, ⊤), pullbackGlobalSections g L s =
      e.hom.app ⊤ (divisorSheafGlobalSection D₀) ∧ (Stacks.Divisors.zeroScheme Y L s).comap g = D₀ := by
  have : SheafOfModules.IsInvertible Y₀.sheaf.obj Y₀.ringCatSheaf.property
      ((Scheme.Modules.pullback g).obj L) := Stacks.Divisors.pullback_isInvertible g L
  obtain ⟨s, hs⟩ := surjective_pullbackGlobalSections_of_fibreH1 φ hφ f f₀ g hsq U hU hUaff L hH1
    (e.hom.app ⊤ (divisorSheafGlobalSection D₀))
  refine ⟨s, hs, ?_⟩
  rw [← Stacks.Divisors.zeroScheme_pullback, hs]
  exact (Stacks.AbelMap.zeroScheme_hom_app e _).trans
    (Stacks.Divisors.zeroScheme_canonicalSection D₀)

omit hNoeth hProper hFlat hU hUaff hH1 hφ in
/-- A lift of the canonical section is nonzero on each fibre covered by a reduced fibre carrying
an effective Cartier divisor. -/
theorem canonicalSection_lift_fiber_ne_zero
    (hpoints : Function.Surjective (Spec.map (CommRingCat.ofHom φ)))
    (D₀ : Y₀.IdealSheafData) [IsEffectiveCartierDivisor D₀]
    (e : divisorSheaf D₀ ≅ (Scheme.Modules.pullback g).obj L)
    (hNonempty : ∀ x₀, Nonempty (f₀.fiber x₀))
    (hCartier : ∀ x₀, IsEffectiveCartierDivisor (D₀.comap (f₀.fiberι x₀)))
    (s : Γ(L, ⊤)) (hs : pullbackGlobalSections g L s =
      e.hom.app ⊤ (divisorSheafGlobalSection D₀)) (x : Spec (.of A)) :
    pullbackGlobalSections (f.fiberι x) L s ≠ 0 := by
  obtain ⟨x₀, rfl⟩ := hpoints x
  let b := Spec.map (CommRingCat.ofHom φ)
  have : Nonempty (f₀.fiber x₀) := hNonempty x₀
  have : SheafOfModules.IsInvertible Y₀.sheaf.obj Y₀.ringCatSheaf.property
      ((Scheme.Modules.pullback g).obj L) := Stacks.Divisors.pullback_isInvertible g L
  have comm : (f₀.fiberι x₀ ≫ g) ≫ f =
      (pullback.snd f₀ ((Spec (.of A₀)).fromSpecResidueField x₀) ≫
        Spec.map (b.residueFieldMap x₀)) ≫
          (Spec (.of A)).fromSpecResidueField (b x₀) := by
    change (pullback.fst f₀ _ ≫ g) ≫ f = _
    rw [Category.assoc, hsq.w, ← Category.assoc, pullback.condition, Category.assoc,
      Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  let m : f₀.fiber x₀ ⟶ f.fiber (b x₀) := pullback.lift (f₀.fiberι x₀ ≫ g) _ comm
  refine Stacks.AbelMap.pullbackGlobalSections_ne_zero_of_comp g (f₀.fiberι x₀)
    (f.fiberι (b x₀)) m (pullback.lift_fst _ _ _) L s ?_
  rw [hs]
  exact Stacks.AbelMap.pullbackGlobalSections_ne_zero _ D₀ (hCartier x₀) _ e

/-- The canonical section lifts to a relative effective Cartier divisor under the fibrewise
vanishing hypothesis. Its subscheme is flat over the affine base. -/
theorem exists_relativeCartier_lift [LocallyOfFinitePresentation f]
    [∀ x : Spec (.of A), IsIntegral (f.fiber x)]
    (hpoints : Function.Surjective (Spec.map (CommRingCat.ofHom φ)))
    (D₀ : Y₀.IdealSheafData) [IsEffectiveCartierDivisor D₀]
    (e : divisorSheaf D₀ ≅ (Scheme.Modules.pullback g).obj L)
    (hNonempty : ∀ x₀, Nonempty (f₀.fiber x₀))
    (hCartier : ∀ x₀, IsEffectiveCartierDivisor (D₀.comap (f₀.fiberι x₀))) :
    ∃ (s : Γ(L, ⊤)),
      pullbackGlobalSections g L s = e.hom.app ⊤ (divisorSheafGlobalSection D₀) ∧
      (Stacks.Divisors.zeroScheme Y L s).comap g = D₀ ∧
      Stacks.Divisors.IsRelativeEffectiveCartierDivisor f (Stacks.Divisors.zeroScheme Y L s) := by
  obtain ⟨s, hs, hcomap⟩ := exists_canonicalSection_lift φ hφ f f₀ g hsq U hU hUaff L hH1 D₀ e
  exact ⟨s, hs, hcomap, Stacks.AbelMap.isRelativeEffectiveCartierDivisor_zeroScheme L f s
    (canonicalSection_lift_fiber_ne_zero φ f f₀ g hsq L hpoints D₀ e hNonempty hCartier s hs)⟩

#print axioms surjective_pullbackGlobalSections_of_fibreH1
#print axioms exists_canonicalSection_lift
#print axioms exists_relativeCartier_lift

end HartshorneC.IncidenceAbel

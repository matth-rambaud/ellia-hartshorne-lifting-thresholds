module

public import HartshorneC.IncidenceOddProjectionBoundary
public import HartshorneC.IncidenceOddProjectionDerivativeJets

/-! Derivatives along a smooth boundary curve of a projection chart. -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom CategoryTheory
open Stacks.Bertini

namespace HartshorneC
set_option backward.isDefEq.respectTransparency false

/-- Pullback of functions carries second-jet separation through a closed
immersion. -/
theorem secondJets_appTop_of_isClosedImmersion {V : Type}
    {Y X : Scheme} (i : Y ⟶ X) [IsClosedImmersion i]
    (ψ : V → Γ(X, ⊤))
    (hjet : ∀ x : X, IsClosed ({x} : Set X) → ∀ a : X.presheaf.stalk x,
      ∃ v, (X.presheaf.Γgerm x).hom (ψ v) - a ∈
        IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ 3)
    (y : Y) (hy : IsClosed ({y} : Set Y)) :
    ∀ a : Y.presheaf.stalk y, ∃ v, (Y.presheaf.Γgerm y).hom (i.appTop (ψ v)) - a ∈
      IsLocalRing.maximalIdeal (Y.presheaf.stalk y) ^ 3 := by
  intro a
  obtain ⟨b, hb⟩ := i.stalkMap_surjective y a
  have hx : IsClosed ({i y} : Set X) := by
    simpa only [Set.image_singleton] using (i.isClosedEmbedding.isClosedMap _ hy)
  obtain ⟨v, hv⟩ := hjet (i y) hx b
  refine ⟨v, ?_⟩
  have he := i.germ_stalkMap_apply ⊤ y trivial (ψ v)
  change (i.stalkMap y).hom ((X.presheaf.Γgerm (i y)).hom (ψ v)) =
    (Y.presheaf.Γgerm y).hom (i.appTop (ψ v)) at he
  rw [← he, ← hb, ← map_sub,
    ← IsLocalRing.map_maximalIdeal_of_surjective _ (i.stalkMap_surjective y), ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hv

/-- Pullback of chart functions is linear over the field of definition. -/
def appTopFunctionsLinear {k : Type} [Field k] {Y X : Scheme}
    (i : Y ⟶ X) (f : X ⟶ Spec (.of k)) :
    globalSections k f X.unitModule →ₗ[k] globalSections k (i ≫ f) Y.unitModule where
  toFun := i.appTop
  map_add' := map_add _
  map_smul' c a := by
    let cX : Γ(X, ⊤) := baseRingHom k f c
    let cY : Γ(Y, ⊤) := baseRingHom k (i ≫ f) c
    have hc : cY = i.appTop cX := by
      change ((Scheme.ΓSpecIso (.of k)).inv ≫ (i ≫ f).appTop) c =
        i.appTop (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) c)
      rw [Scheme.Hom.comp_appTop, ← Category.assoc, ConcreteCategory.comp_apply]
    change i.appTop (cX * (show Γ(X, ⊤) from a)) = cY * i.appTop a
    rw [map_mul, hc]

/-- On a smooth boundary curve, the derivatives of a second-jet-generating
chart family generate its cotangent line bundle. -/
theorem generates_relativeDerivativeFamily_on_closed_curve
    {k V : Type} [Field k] [IsAlgClosed k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {Y X : Scheme} (i : Y ⟶ X) [IsClosedImmersion i] (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 (i ≫ f)]
    (ψ : V →ₗ[k] globalSections k f X.unitModule) (h₂ : IsUnit (2 : k))
    (hjet : ∀ x : X, IsClosed ({x} : Set X) → ∀ a : X.presheaf.stalk x,
      ∃ v, (X.presheaf.Γgerm x).hom (ψ v) - a ∈
        IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ 3) :
    let ψY : V →ₗ[k] globalSections k ((i ≫ f) ≫ 𝟙 _) Y.unitModule :=
      Category.comp_id (i ≫ f) ▸ (appTopFunctionsLinear i f).comp ψ
    (relativeDerivativeFamily (i ≫ f) (𝟙 _) ψY).Generates := by
  dsimp only
  let ψY := (appTopFunctionsLinear i f).comp ψ
  let D := relativeDerivativeFamily (i ≫ f) (𝟙 _) ψY
  have hs : Smooth (i ≫ f) := SmoothOfRelativeDimension.smooth 1 _
  let hft : LocallyOfFiniteType (i ≫ f) :=
    ⟨fun {_} hU {_} hV e => RingHom.FiniteType.of_finitePresentation
      (hs.smooth_appLE hU hV e).finitePresentation⟩
  let : LocallyOfFiniteType ((i ≫ f) ≫ 𝟙 _) := by
    simpa only [Category.comp_id] using
      hft
  let : LocallyOfFiniteType D.toBase := ‹LocallyOfFiniteType ((i ≫ f) ≫ 𝟙 _)›
  change D.Generates
  refine derivativeFamily_generates_of_surjective_evalVector D fun y hy => ?_
  refine surjective_evalVector_relativeDerivativeFamily_of_second_jets
    (i ≫ f) (𝟙 _) ψY h₂ y hy ?_
  intro a
  obtain ⟨v, hv⟩ := secondJets_appTop_of_isClosedImmersion i ψ hjet y hy a
  refine ⟨v, ?_⟩
  change (Y.presheaf.Γgerm y).hom (i.appTop (ψ v)) - a ∈ _
  exact hv

#print axioms secondJets_appTop_of_isClosedImmersion
#print axioms generates_relativeDerivativeFamily_on_closed_curve

end HartshorneC

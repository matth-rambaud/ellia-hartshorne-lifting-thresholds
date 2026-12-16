module

public import HartshorneC.PinchCurveTwist
public import HartshorneC.PinchSurfaceBaseChangeCharts
public import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.DegreeSectionBaseChange

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Divisors Stacks.ProjectiveCohomology

namespace HartshorneC

/-- Integer twists on an embedded scheme commute with arbitrary coefficient
change in the ambient projective space. -/
def embeddedTwist_baseChangeIso {A K : Type} [CommRing A] [CommRing K] (f : A →+* K)
    {X X₀ : Scheme} {i : X ⟶ polynomialP3 (.of A)} {i₀ : X₀ ⟶ polynomialP3 (.of K)}
    {u : X₀ ⟶ X} (h : u ≫ i = i₀ ≫ modRed f) (m : ℤ) :
    (Scheme.Modules.pullback u).obj (embeddedTwist i m) ≅ embeddedTwist i₀ m :=
  (Scheme.Modules.pullbackComp u i).app _ ≪≫
    (Scheme.Modules.pullbackCongr h).app _ ≪≫
    (Scheme.Modules.pullbackComp i₀ (modRed f)).symm.app _ ≪≫
    (Scheme.Modules.pullback i₀).mapIso (projModelTwistTransport 3 f m)

/-- The twisted associated sheaf of a Cartier member commutes with any
coefficient change for which the Cartier pullback is defined. -/
def twistedCartierSheaf_baseChangeIso {A K : Type} [CommRing A] [CommRing K] (f : A →+* K)
    {X X₀ : Scheme} {i : X ⟶ polynomialP3 (.of A)} {i₀ : X₀ ⟶ polynomialP3 (.of K)}
    {u : X₀ ⟶ X} (h : u ≫ i = i₀ ≫ modRed f) (C : X.IdealSheafData)
    [IsEffectiveCartierDivisor C] [IsPullbackDefined u C] (m : ℤ) :
    (Scheme.Modules.pullback u).obj (twistedCartierSheaf i C m) ≅
      twistedCartierSheaf i₀ (C.comap u) m :=
  Stacks.RelativeVeryAmple.pullbackTensorModulesIso u _ _ ≪≫
    Stacks.RelativeVeryAmple.tensorModulesMapIso _ (invertibleSheafPullbackIso u C)
      (embeddedTwist_baseChangeIso f h m)

/-- A coefficient extension of fields is a flat morphism of spectra. -/
theorem flat_specMap_fieldExtension {k K : Type} [Field k] [Field K] (f : k →+* K) :
    Flat (Spec.map (CommRingCat.ofHom f)) := by
  let : Algebra k K := f.toAlgebra
  have h : Module.Flat k K := inferInstance
  exact (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (RingHom.flat_algebraMap_iff.mpr h)

/-- The class of a twisted Cartier curve after field extension is the
pullback of the prescribed original line bundle. -/
theorem twistedCartierClass_baseChange_field {k K : Type} [Field k] [Field K] (f : k →+* K)
    {X X₀ C₀ : Scheme} {i : X ⟶ polynomialP3 (.of k)} {i₀ : X₀ ⟶ polynomialP3 (.of K)}
    {u : X₀ ⟶ X} (h : IsPullback u i₀ i (modRed f))
    (C : X.IdealSheafData) (hC : IsEffectiveCartierDivisor C)
    {j₀ : C₀ ⟶ X₀} {v : C₀ ⟶ C.subscheme} (hc : IsPullback j₀ v u C.subschemeι)
    (m : ℤ) (N : X.Modules) (e : twistedCartierSheaf i C m ≅ N) :
    IsEffectiveCartierDivisor j₀.ker ∧
      Nonempty (twistedCartierSheaf i₀ j₀.ker m ≅ (Scheme.Modules.pullback u).obj N) := by
  have hbase := h.paste_vert (isPullback_projModelToSpec k K 3 f).flip
  have : Flat u := MorphismProperty.of_isPullback (P := @Flat) hbase.flip (flat_specMap_fieldExtension f)
  have hCpull : IsPullbackDefined u C := isPullbackDefined_of_flat u C hC
  have hk : j₀.ker = C.comap u := by
    rw [cartier_ker_eq_comap hc, Scheme.IdealSheafData.ker_subschemeι]
  have hD₀ : IsEffectiveCartierDivisor j₀.ker := hk.symm ▸ hCpull
  have := hC
  have := hCpull
  refine ⟨hD₀, ⟨?_⟩⟩
  exact eqToIso (congrArg (fun I => twistedCartierSheaf i₀ I m) hk) ≪≫
    (twistedCartierSheaf_baseChangeIso f h.w C m).symm ≪≫ (Scheme.Modules.pullback u).mapIso e

attribute [local instance] MvPolynomial.gradedAlgebra

/-- In any projective model of the field-extended curve, its closed
immersion factors through the new hypersurface with the same pulled-back
twisted Cartier class. -/
theorem exists_cartierClass_on_projectiveHypersurface_baseChange_field
    {k K : Type} [Field k] [Field K] (f : k →+* K)
    {d : ℕ} (q : grading k d) (C : (projectiveHypersurface q).IdealSheafData)
    (hC : IsEffectiveCartierDivisor C)
    (m : ℤ) (N : (projectiveHypersurface q).Modules)
    (e : twistedCartierSheaf (projectiveHypersurfaceι q) C m ≅ N)
    {Z : Scheme} {i₀ : Z ⟶ polynomialP3 (.of K)} {v : Z ⟶ C.subscheme}
    (h : IsPullback v i₀ (C.subschemeι ≫ projectiveHypersurfaceι q) (modRed f)) :
    let a := GradedRingHom.gradedAddHom (polyRed f) d q
    ∃ (g : projectiveHypersurface a ⟶ projectiveHypersurface q)
      (j₀ : Z ⟶ projectiveHypersurface a),
      IsPullback g (projectiveHypersurfaceι a) (projectiveHypersurfaceι q) (modRed f) ∧
      j₀ ≫ projectiveHypersurfaceι a = i₀ ∧ IsEffectiveCartierDivisor j₀.ker ∧
      Nonempty (twistedCartierSheaf (projectiveHypersurfaceι a) j₀.ker m ≅
        (Scheme.Modules.pullback g).obj N) := by
  obtain ⟨g, hg⟩ := projectiveHypersurface_pullback f q
  have hw : i₀ ≫ modRed f = (v ≫ C.subschemeι) ≫ projectiveHypersurfaceι q := by
    rw [Category.assoc, ← h.w]
  let j₀ := hg.lift i₀ (v ≫ C.subschemeι) hw
  have hj := hg.lift_fst i₀ (v ≫ C.subschemeι) hw
  have heq : v ≫ C.subschemeι = j₀ ≫ g := (hg.lift_snd _ _ _).symm
  have hc := (IsPullback.of_bot (hj.symm ▸ h) heq hg.flip).flip
  obtain ⟨hC₀, he₀⟩ := twistedCartierClass_baseChange_field f hg.flip C hC hc m N e
  exact ⟨g, j₀, hg.flip, hj, hC₀, he₀⟩

#print axioms twistedCartierClass_baseChange_field
#print axioms exists_cartierClass_on_projectiveHypersurface_baseChange_field

end HartshorneC

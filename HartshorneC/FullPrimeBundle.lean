module

public import HartshorneC.FullCubicSurface
public import HartshorneC.FullRatioRecovery

/-! Transfer recovery from the full split arrangement to a descended class. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Divisors Stacks.ProjectiveCohomology HartshorneC.Ratios

namespace HartshorneC.Full

attribute [local instance] MvPolynomial.gradedAlgebra

variable {p d : ℕ} [Fact p.Prime]

/-- The equation obtained by extending the coefficients to the cubic field. -/
abbrev cubicEquation (q : grading (ZMod p) d) : grading (PrimePlane.CubicField p) d :=
  GradedRingHom.gradedAddHom (polyRed (PrimePlane.primeMap p)) d q

theorem map_cubicEquation {K : Type} [Field K] (q : grading (ZMod p) d)
    (f : ZMod p →+* K) (η : PrimePlane.CubicField p →+* K) :
    GradedRingHom.gradedAddHom (polyRed η) d (cubicEquation q) =
      GradedRingHom.gradedAddHom (polyRed f) d q := by
  apply Subtype.ext
  change MvPolynomial.map η (MvPolynomial.map (PrimePlane.primeMap p) (q : Poly _)) =
    MvPolynomial.map f (q : Poly _)
  rw [MvPolynomial.map_map, show η.comp (PrimePlane.primeMap p) = f from Subsingleton.elim _ _]

theorem LabelledSurface.fieldExtended_of_bound {σ : Shape} {k : Type} [Field k]
    {D : Configuration σ k} {q : grading k d} (F : LabelledSurface D q)
    (h : ∀ {K : Type} [Field K] (η : k →+* K) {a : grading K d}
      (G : LabelledSurface (D.baseExtend η) a), G.Good) :
    FieldExtendedBundleRecovery D q (ratioModule F.leftIdeal F.rightIdeal) := by
  apply F.fieldExtended_of_good
  intro K _ η a u hu ha
  exact h η (F.baseExtend η hu ha)

/-- Every further base change of the prime-field class is the prescribed
recovery class if the residue field contains the cubic field. -/
theorem bundleRecovery_after_cubic_baseChange
    {q : grading (ZMod p) d}
    {g₀ : projectiveHypersurface (cubicEquation q) ⟶ projectiveHypersurface q}
    (hg₀ : IsPullback g₀ (projectiveHypersurfaceι (cubicEquation q)) (projectiveHypersurfaceι q)
      (modRed (PrimePlane.primeMap p)))
    {M : (projectiveHypersurface q).Modules}
    {N : (projectiveHypersurface (cubicEquation q)).Modules}
    (eM : (Scheme.Modules.pullback g₀).obj M ≅ N)
    (hrec : FieldExtendedBundleRecovery (cubicConfiguration p) (cubicEquation q) N)
    {K : Type} [Field K] (f : ZMod p →+* K) (η : PrimePlane.CubicField p →+* K)
    {g : projectiveHypersurface (GradedRingHom.gradedAddHom (polyRed f) d q) ⟶
      projectiveHypersurface q}
    (hg : IsPullback g (projectiveHypersurfaceι (GradedRingHom.gradedAddHom (polyRed f) d q))
      (projectiveHypersurfaceι q) (modRed f)) :
    BundleRecovery (cubicConfiguration p) η (GradedRingHom.gradedAddHom (polyRed f) d q)
      ((Scheme.Modules.pullback g).obj M) := by
  let a := GradedRingHom.gradedAddHom (polyRed f) d q
  have he := map_cubicEquation q f η
  obtain ⟨v, hv⟩ : ∃ v : projectiveHypersurface a ⟶ projectiveHypersurface (cubicEquation q),
      IsPullback v (projectiveHypersurfaceι a) (projectiveHypersurfaceι (cubicEquation q))
        (modRed η) := by
    change (fun a => ∃ v : projectiveHypersurface a ⟶ projectiveHypersurface (cubicEquation q),
      IsPullback v (projectiveHypersurfaceι a) (projectiveHypersurfaceι (cubicEquation q))
        (modRed η)) a
    have he' : GradedRingHom.gradedAddHom (polyRed η) d (cubicEquation q) = a := he
    rw [← he']
    obtain ⟨v, hv⟩ := projectiveHypersurface_pullback η (cubicEquation q)
    exact ⟨v, hv.flip⟩
  have hrec' : BundleRecovery (cubicConfiguration p) η a ((Scheme.Modules.pullback v).obj N) := by
    have H := hrec K η
    dsimp only at H
    rw [he] at H
    exact H v hv
  have hηf : η.comp (PrimePlane.primeMap p) = f := Subsingleton.elim _ _
  have hgg : v ≫ g₀ = g := by
    apply (cancel_mono (projectiveHypersurfaceι q)).mp
    rw [Category.assoc, hg₀.w, ← Category.assoc, hv.w, Category.assoc,
      projModelMap_comp _ _ _ 3 (PrimePlane.primeMap p) η, hηf, hg.w]
  let e : (Scheme.Modules.pullback g).obj M ≅ (Scheme.Modules.pullback v).obj N :=
    eqToIso (congrArg (fun w => (Scheme.Modules.pullback w).obj M) hgg.symm) ≪≫
      (Scheme.Modules.pullbackComp v g₀).symm.app M ≪≫ (Scheme.Modules.pullback v).mapIso eM
  intro R _ _ _ _ red hs π r hπ hr hπ₀ b _ u hu hu' L hL hL₀
  exact hrec' R red hs π r hπ hr hπ₀ b u hu hu' L hL (hL₀.map (fun h => h ≪≫ e))

#print axioms map_cubicEquation
#print axioms LabelledSurface.fieldExtended_of_bound
#print axioms bundleRecovery_after_cubic_baseChange

end HartshorneC.Full

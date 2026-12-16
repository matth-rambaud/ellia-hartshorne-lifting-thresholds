module

public import HartshorneC.DivisorWittSerre
public import HartshorneC.DivisorWittOverlapData
public import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres

/-! Read the local Witt pairing in frames of the line bundle and of the
one-forms. The resulting cochain is the Čech differential of the primitive
forms and hence the projected discrepancy has zero cohomology class. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian TopologicalSpace Opposite
open HartshorneC.Cech
open scoped BigOperators

namespace HartshorneC.WittCurve

universe u

variable {X : Scheme.{u}} {L F M : X.Modules} {U W : X.Opens}

/-- The restriction of functions to a smaller open. -/
abbrev restrictFunction (h : U ≤ W) : Γ(X, W) →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE h).op).hom

/-- The restriction of sections, retaining the module structure on the
source and target section spaces. -/
abbrev restrictSection (h : U ≤ W) (s : Γ(M, W)) : Γ(M, U) :=
  (res h).app M s

private theorem restrictSection_smul (h : U ≤ W) (r : Γ(X, W)) (s : Γ(M, W)) :
    restrictSection h (r • s) = restrictFunction h r • restrictSection h s :=
  M.val.map_smul (homOfLE h).op r s

variable {J : Type u} (V : J → X.Opens)

/-- The coefficient of the Čech differential of the primitive forms in the
first differential frame on an overlap. -/
theorem diff_primitive_frames (a b : J) (A : ∀ i, Γ(X, V i)) (dz : ∀ i, Γ(M, V i))
    (jac : Γ(X, V a ⊓ V b))
    (hframe : restrictSection (inf_le_right : V a ⊓ V b ≤ V b) (dz b) =
      jac • restrictSection (inf_le_left : V a ⊓ V b ≤ V a) (dz a)) :
    diff V (fun i => (A i) • dz i) a b =
      (restrictFunction (inf_le_left : V a ⊓ V b ≤ V a) (A a) -
        jac * restrictFunction (inf_le_right : V a ⊓ V b ≤ V b) (A b)) •
      restrictSection (inf_le_left : V a ⊓ V b ≤ V a) (dz a) := by
  change (restrictSection inf_le_left ((A a) • dz a) : Γ(M, V a ⊓ V b)) -
    restrictSection inf_le_right ((A b) • dz b) = _
  rw [restrictSection_smul, restrictSection_smul, hframe, smul_smul, mul_comm _ jac, sub_smul]
  rfl

/-- Four divided section discrepancies projected to their coefficient
module, using a local frame of the coordinate line bundle. -/
def projectedDiscrepancy (projection : Fin 4 → (L ⟶ F)) (frame : Γ(L, U))
    (v : Fin 4 → Γ(X, U)) : Γ(F, U) :=
  ∑ i, (projection i).app U (v i • frame)

/-- Contraction of the projected discrepancy in a frame is the dot product
of the four divided differences with the local test coefficients. -/
theorem projectedDiscrepancy_app (projection : Fin 4 → (L ⟶ F)) (t : F ⟶ M)
    (frame : Γ(L, U)) (dz : Γ(M, U)) (v g : Fin 4 → Γ(X, U))
    (hg : ∀ i, (projection i ≫ t).app U frame = g i • dz) :
    t.app U (projectedDiscrepancy projection frame v) = dot g v • dz := by
  have hdot : dot g v = ∑ i, g i * v i := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change dot g v = g 0 * v 0 + (g 1 * v 1 + (g 2 * v 2 + g 3 * v 3))
    unfold dot
    ring
  rw [projectedDiscrepancy, map_sum, hdot, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  calc
    t.app U ((projection i).app U (v i • frame)) =
        t.app U (v i • (projection i).app U frame) := by
      rw [Scheme.Modules.Hom.app_smul]
    _ = v i • t.app U ((projection i).app U frame) :=
      Scheme.Modules.Hom.app_smul t (v i) ((projection i).app U frame)
    _ = v i • (projection i ≫ t).app U frame := rfl
    _ = (g i * v i) • dz := by rw [hg, smul_smul, mul_comm]

private theorem charTwo_sections_of_ne_bot {k : Type u} [Field k] [CharP k 2]
    (p : X ⟶ Spec (.of k)) {U : X.Opens} (hU : U ≠ ⊥) : CharP Γ(X, U) 2 := by
  have hn : (U : Set X).Nonempty := by
    by_contra he
    apply hU
    apply SetLike.coe_injective
    exact Set.not_nonempty_iff_eq_empty.mp he
  obtain ⟨x, hx⟩ := hn
  have : Nontrivial Γ(X, U) := (X.presheaf.germ U x hx).hom.domain_nontrivial
  let r : k →+* Γ(X, U) := (p.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  exact charP_of_injective_ringHom r.injective 2

variable {V}

/-- On a smooth proper curve in characteristic two, actual lifted overlap
carries yield a correction of the projected discrepancy. A nonempty
intersection is supplied with its arithmetic data, the projection of the
four divided differences and the coefficients of the differential-valued
test. Empty intersections have no correction condition. -/
theorem exists_correction_of_projected_witt_carries
    {k : Type u} [Field k] [CharP k 2] [Nonempty X]
    (p : X ⟶ Spec (.of k)) [IsProper p] [SmoothOfRelativeDimension 1 p]
    [F.IsQuasicoherent] (hV : ⊤ ≤ iSup V)
    (projection : Fin 4 → (L ⟶ F))
    (q : ∀ a b, (sections (V a ⊓ V b)).obj F) (hq : Cocycle V F q)
    (ell : ∀ a, Γ(L, V a)) (dz : ∀ a, Γ(Scheme.Hom.relativeDifferentials p, V a))
    (jac : ∀ a b, Γ(X, V a ⊓ V b))
    (hframe : ∀ a b,
      restrictSection (inf_le_right : V a ⊓ V b ≤ V b) (dz b) = jac a b •
        restrictSection (inf_le_left : V a ⊓ V b ≤ V a) (dz a))
    (hcarry : ∀ t : F ⟶ Scheme.Hom.relativeDifferentials p,
      ∃ A : ∀ a, Γ(X, V a), ∀ a b, V a ⊓ V b ≠ ⊥ →
        ∃ W : OverlapData Γ(X, V a ⊓ V b) (jac a b)
          (restrictFunction (inf_le_left : V a ⊓ V b ≤ V a) (A a))
          (restrictFunction (inf_le_right : V a ⊓ V b ≤ V b) (A b)),
          q a b = projectedDiscrepancy projection
            (restrictSection (inf_le_left : V a ⊓ V b ≤ V a) (ell a)) (W.reduce ∘ W.divided) ∧
          ∀ i, (projection i ≫ t).app (V a ⊓ V b)
            (restrictSection (inf_le_left : V a ⊓ V b ≤ V a) (ell a)) =
            W.g i • restrictSection (inf_le_left : V a ⊓ V b ≤ V a) (dz a)) :
    ∃ η : ∀ a, (sections (V a)).obj F, ∀ a b, diff V η a b = q a b := by
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have := geometricallyReduced_of_smooth p
  have : AlgebraicGeometry.IsReduced X := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian p
  apply exists_correction_of_differential_coboundaries p V hV q hq
  intro t
  obtain ⟨A, hA⟩ := hcarry t
  refine ⟨fun a => (A a) • dz a, fun a b => ?_⟩
  by_cases hempty : V a ⊓ V b = ⊥
  · have hs : Subsingleton Γ(Scheme.Hom.relativeDifferentials p, V a ⊓ V b) := by
      rw [hempty]
      exact Module.subsingleton Γ(X, (⊥ : X.Opens)) _
    exact @Subsingleton.elim _ hs _ _
  · have : CharP Γ(X, V a ⊓ V b) 2 := charTwo_sections_of_ne_bot p hempty
    obtain ⟨W, hqW, hg⟩ := hA a b hempty
    have hW := W.contraction_eq_primitive
    rw [diff_primitive_frames V a b A dz (jac a b) (hframe a b), sub_eq_add_of_charTwo, ← hW, hqW]
    exact (projectedDiscrepancy_app projection t _ _ _ _ hg).symm

#print axioms exists_correction_of_projected_witt_carries

end HartshorneC.WittCurve

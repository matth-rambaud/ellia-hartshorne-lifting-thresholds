module

public import HartshorneC.DivisorWittSerre
public import StacksFrontier.AlgebraicGeometry.QuasicoherentBasicOpen.LocalSections
import Mathlib.Tactic.Abel

/-! Lift a normal correction on an affine cover to ambient tangent sections.
The corrected discrepancy is the image of a Čech cocycle of tangent sections
on the same cover. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TopologicalSpace Opposite

namespace HartshorneC.Cech

universe u

variable {X : Scheme.{u}} {J : Type u} {V : J → X.Opens}

private theorem res_res {F : X.Modules} {U W Z : X.Opens} (h : U ≤ W) (h' : W ≤ Z)
    (s : (sections Z).obj F) : (res h).app F ((res h').app F s) = (res (h.trans h')).app F s :=
  secRestrict_app_comp X.ringCatSheaf h h' F s

/-- A coboundary is a cocycle, in the sign convention of `diff`. -/
theorem cocycle_diff {F : X.Modules} (v : ∀ a, (sections (V a)).obj F) :
    Cocycle V F (diff V v) := by
  intro a b c
  simp only [diff, map_sub, res_res]
  abel

/-- Subtracting cocycles pointwise gives a cocycle. -/
theorem cocycle_sub {F : X.Modules} {q r : ∀ a b, (sections (V a ⊓ V b)).obj F}
    (hq : Cocycle V F q) (hr : Cocycle V F r) : Cocycle V F (fun a b => q a b - r a b) := by
  intro a b c
  simp only [map_sub]
  rw [sub_add_sub_comm, hq a b c, hr a b c]

private theorem sections_lift_of_shortExact {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (U : X.Opens) (s : (sections U).obj S.X₂)
    (hs : (sections U).map S.g s = 0) :
    ∃ z : (sections U).obj S.X₁, (sections U).map S.f z = s := by
  let T : X.Modules ⥤ ModuleCat Γ(X, U) := SheafOfModules.evaluation X.ringCatSheaf (op U)
  let : T.PreservesZeroMorphisms := ⟨by intros; rfl⟩
  let : PreservesFiniteLimits T := inferInstanceAs
    (PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf (op U)))
  let : Mono S.f := hS.mono_f
  have hex := hS.exact.map_of_mono_of_preservesKernel T inferInstance inferInstance
  exact (ShortComplex.moduleCat_exact_iff _).1 hex s hs

/-- A cocycle of the middle term whose quotient is a coboundary can be
corrected into a cocycle of the kernel on the original affine cover. -/
theorem exists_kernel_cocycle_of_quotient_coboundary {S : ShortComplex X.Modules}
    [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    (hS : S.ShortExact) (hV : ∀ a, IsAffineOpen (V a))
    (q : ∀ a b, (sections (V a ⊓ V b)).obj S.X₂) (hq : Cocycle V S.X₂ q)
    (n : ∀ a, (sections (V a)).obj S.X₃)
    (hn : ∀ a b, diff V n a b = mapCocycle S.g q a b) :
    ∃ v : ∀ a, (sections (V a)).obj S.X₂,
      ∃ τ : ∀ a b, (sections (V a ⊓ V b)).obj S.X₁,
        Cocycle V S.X₁ τ ∧
          (∀ a, (sections (V a)).map S.g (v a) = n a) ∧
          ∀ a b, mapCocycle S.f τ a b = q a b - diff V v a b := by
  let : Mono S.f := hS.mono_f
  let : Epi S.g := hS.epi_g
  have hlift (a : J) : ∃ v : (sections (V a)).obj S.X₂, (sections (V a)).map S.g v = n a :=
    surjective_app_of_epi_of_isAffineOpen S.g (hV a) (n a)
  choose v hv using hlift
  let r (a b : J) := q a b - diff V v a b
  have hr : Cocycle V S.X₂ r := cocycle_sub hq (cocycle_diff v)
  have hk (a b : J) : (sections (V a ⊓ V b)).map S.g (r a b) = 0 := by
    change (sections (V a ⊓ V b)).map S.g (q a b - diff V v a b) = 0
    rw [map_sub, ← diff_map]
    simp only [hv, hn, mapCocycle, sub_self]
  choose τ hτ using fun a b => sections_lift_of_shortExact hS _ _ (hk a b)
  refine ⟨v, τ, ?_, hv, hτ⟩
  intro a b c
  apply mono_sections S.f (V a ⊓ V b ⊓ V c)
  simp only [map_add, ← res_map, hτ]
  exact hr a b c

/-- On a smooth proper curve, a middle-term discrepancy can be corrected
into the kernel when every differential-valued contraction of its quotient
is a coboundary. This produces the cocycle for gluing the corrected local
maps along the original affine cover. -/
theorem exists_kernel_cocycle_of_differential_coboundaries {k : Type u} [Field k]
    [Nonempty X] (p : X ⟶ Spec (.of k)) [IsProper p] [SmoothOfRelativeDimension 1 p]
    {S : ShortComplex X.Modules} [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    (hS : S.ShortExact) (hcover : ⊤ ≤ iSup V) (hV : ∀ a, IsAffineOpen (V a))
    (q : ∀ a b, (sections (V a ⊓ V b)).obj S.X₂) (hq : Cocycle V S.X₂ q)
    (h : ∀ t : S.X₃ ⟶ Scheme.Hom.relativeDifferentials p,
      ∃ n : ∀ a, (sections (V a)).obj (Scheme.Hom.relativeDifferentials p),
        ∀ a b, diff V n a b = mapCocycle t (mapCocycle S.g q) a b) :
    ∃ v : ∀ a, (sections (V a)).obj S.X₂,
      ∃ τ : ∀ a b, (sections (V a ⊓ V b)).obj S.X₁,
        Cocycle V S.X₁ τ ∧ ∀ a b, mapCocycle S.f τ a b = q a b - diff V v a b := by
  obtain ⟨n, hn⟩ := WittCurve.exists_correction_of_differential_coboundaries
    p V hcover _ (cocycle_map S.g hq) h
  obtain ⟨v, τ, hτ, _, hv⟩ := exists_kernel_cocycle_of_quotient_coboundary hS hV q hq n hn
  exact ⟨v, τ, hτ, hv⟩

#print axioms exists_kernel_cocycle_of_quotient_coboundary
#print axioms exists_kernel_cocycle_of_differential_coboundaries

end HartshorneC.Cech

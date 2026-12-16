module

public import HartshorneC.IncidenceAbelLocal

/-! Sections and their zero schemes restrict compatibly to smaller affine base opens. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace HartshorneC.IncidenceAbel

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {S S₀ Y Y₀ : Scheme.{u}} {f : Y ⟶ S} {f₀ : Y₀ ⟶ S₀}
  {b : S₀ ⟶ S} {r : Y₀ ⟶ Y} (hsq : IsPullback r f₀ f b)

/-- The transition map between inverse images of affine base opens. -/
abbrev affineInclusion (f : Y ⟶ S) {V U : S.affineOpens} (h : V.val ≤ U.val) :
    (f ⁻¹ᵁ V.val).toScheme ⟶ (f ⁻¹ᵁ U.val).toScheme :=
  Y.homOfLE (f.preimage_mono h)

variable (L : Y.Modules)

/-- The two ways of restricting a module to the smaller inverse image are isomorphic. -/
def affineModuleRestrictIso {V U : S.affineOpens} (h : V.val ≤ U.val) :
    (Scheme.Modules.pullback (affineInclusion f h)).obj (affineModule f L U) ≅
      affineModule f L V :=
  (Scheme.Modules.pullbackComp (affineInclusion f h) (f ⁻¹ᵁ U.val).ι).app L ≪≫
    (Scheme.Modules.pullbackCongr (Y.homOfLE_ι (f.preimage_mono h))).app L

/-- Restrict a section to a smaller affine base open via pullback. -/
def affineSectionRestrict {V U : S.affineOpens} (h : V.val ≤ U.val)
    (s : Γ(affineModule f L U, ⊤)) : Γ(affineModule f L V, ⊤) :=
  (affineModuleRestrictIso L h).hom.app ⊤ (pullbackGlobalSections (affineInclusion f h) _ s)

variable [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L]

/-- A zero scheme obtained by restricting a section is its scheme-theoretic inverse image. -/
theorem zeroScheme_affineSectionRestrict {V U : S.affineOpens} (h : V.val ≤ U.val)
    (s : Γ(affineModule f L U, ⊤)) :
    Stacks.Divisors.zeroScheme _ _ (affineSectionRestrict L h s) =
      (Stacks.Divisors.zeroScheme _ _ s).comap (affineInclusion f h) := by
  have : SheafOfModules.IsInvertible _ _ ((Scheme.Modules.pullback (affineInclusion f h)).obj
      (affineModule f L U)) := Stacks.Divisors.pullback_isInvertible (affineInclusion f h) _
  exact (Stacks.AbelMap.zeroScheme_hom_app (affineModuleRestrictIso L h) _).trans
    (Stacks.Divisors.zeroScheme_pullback (affineInclusion f h) _ s)

variable [IsClosedImmersion b]

/-- Restriction to a smaller affine base open commutes with the specialization map. -/
@[reassoc]
theorem affineInclusion_affineComparison {V U : S.affineOpens} (h : V.val ≤ U.val) :
    affineInclusion f₀ (V := affinePreimage b V) (U := affinePreimage b U) (b.preimage_mono h) ≫
        affineComparison f f₀ b r hsq U =
      affineComparison f f₀ b r hsq V ≫ affineInclusion f h := by
  let q := affineInclusion f h
  let q₀ := affineInclusion f₀ (V := affinePreimage b V) (U := affinePreimage b U)
    (b.preimage_mono h)
  let jU := (f ⁻¹ᵁ U.val).ι
  let jV := (f ⁻¹ᵁ V.val).ι
  let j₀U := (f₀ ⁻¹ᵁ (affinePreimage b U).val).ι
  let j₀V := (f₀ ⁻¹ᵁ (affinePreimage b V).val).ι
  let rU := affineComparison f f₀ b r hsq U
  let rV := affineComparison f f₀ b r hsq V
  have ha : q ≫ jU = jV := Y.homOfLE_ι _
  have hb : q₀ ≫ j₀U = j₀V := Y₀.homOfLE_ι _
  have hU : j₀U ≫ r = rU ≫ jU := (isPullback_affineComparison_opens f f₀ b r hsq U).w
  have hV : j₀V ≫ r = rV ≫ jV := (isPullback_affineComparison_opens f f₀ b r hsq V).w
  apply (cancel_mono jU).1
  change (q₀ ≫ rU) ≫ jU = (rV ≫ q) ≫ jU
  rw [Category.assoc, ← hU, ← Category.assoc, hb, hV, Category.assoc, ha]

/-- If the zero scheme of a section reduces to a prescribed closed subscheme, that remains true
on every smaller affine base open. -/
theorem zeroScheme_affineSectionRestrict_comap {V U : S.affineOpens} (h : V.val ≤ U.val)
    (s : Γ(affineModule f L U, ⊤)) (D₀ : Y₀.IdealSheafData)
    (hs : (Stacks.Divisors.zeroScheme _ _ s).comap (affineComparison f f₀ b r hsq U) =
      D₀.comap (f₀ ⁻¹ᵁ (affinePreimage b U).val).ι) :
    (Stacks.Divisors.zeroScheme _ _ (affineSectionRestrict L h s)).comap
      (affineComparison f f₀ b r hsq V) = D₀.comap (f₀ ⁻¹ᵁ (affinePreimage b V).val).ι := by
  rw [zeroScheme_affineSectionRestrict, ← Scheme.IdealSheafData.comap_comp,
    ← affineInclusion_affineComparison hsq h, Scheme.IdealSheafData.comap_comp, hs,
    ← Scheme.IdealSheafData.comap_comp]
  exact congrArg (fun q => D₀.comap q) (Y₀.homOfLE_ι _)

#print axioms zeroScheme_affineSectionRestrict_comap

end HartshorneC.IncidenceAbel

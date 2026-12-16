module

public import HartshorneC.RatioGenerator

/-! Lift a prescribed special-fibre generator and compare transition units. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Divisors Stacks.AlgebraicGeometry.SectionsBaseChange
open Stacks.Cohomology.Generators

namespace HartshorneC.Ratios

variable {S T : Scheme.{0}} {L : T.Modules} {M : S.Modules} {g : S ⟶ T}
  {U V W : T.Opens}

def lower (e : (Scheme.Modules.pullback g).obj L ≅ M) (U : T.Opens)
    (s : Γ(L,U)) : Γ(M,g ⁻¹ᵁ U) :=
  e.hom.app _ (pullbackUnitSections g L U s)

theorem lower_smul (e : (Scheme.Modules.pullback g).obj L ≅ M)
    (a : Γ(T,U)) (s : Γ(L,U)) :
    lower e U (a • s) = red g U a • lower e U s := by
  unfold lower
  rw [pullbackUnitSections_smul]
  exact Scheme.Modules.Hom.app_smul _ _ _

theorem lower_res (e : (Scheme.Modules.pullback g).obj L ≅ M)
    (h : V ≤ U) (s : Γ(L,U)) :
    lower e V (resL (L := L) h s) =
      resL (L := M) (g.preimage_mono h) (lower e U s) := by
  unfold lower resL
  rw [pullbackUnitSections_naturality]
  exact e.hom.app_presheaf_map _ _

theorem image_generator {S : Scheme.{0}} {N M : S.Modules} (e : N ≅ M)
    {U : S.Opens} (s : Generator N U) :
    ∃ t : Generator M U, t.val = e.hom.app U s.val := by
  refine ⟨⟨e.hom.app U s.val, fun V h => ?_⟩, rfl⟩
  let f := (Cech.sections V).mapIso e
  have he : Function.Bijective (e.hom.app V) := by
    exact (ConcreteCategory.bijective_of_isIso f.hom)
  have hc := he.comp (generator_bijective (narrow h s))
  refine Eq.mp (congrArg Function.Bijective (show _ = _ from ?_)) hc
  funext r
  change e.hom.app V (r • resL (L := N) h s.val) =
    r • resL (L := M) h (e.hom.app U s.val)
  rw [Scheme.Modules.Hom.app_smul]
  exact congrArg (fun z : Γ(M,V) => r • z) (e.hom.app_presheaf_map _ _)

theorem lift_generator (e : (Scheme.Modules.pullback g).obj L ≅ M)
    (s : Generator L U) (w : Generator ((Scheme.Modules.pullback g).obj L) (g ⁻¹ᵁ U))
    (hw : w.val = pullbackUnitSections g L U s.val) (z : Generator M (g ⁻¹ᵁ U))
    (hs : Function.Surjective (red g U)) {t : Γ(T,U)}
    (hk : RingHom.ker (red g U) = Ideal.span {t}) (hn : IsNilpotent t) :
    ∃ a : Generator L U, lower e U a.val = z.val := by
  obtain ⟨v,hv⟩ := image_generator e w
  obtain ⟨b,hb,hbz⟩ := unit_between v z
  obtain ⟨a,rfl⟩ := hs b
  have ha := unit_of_reduction hs hk hn hb
  let y : Generator L U := generatorSectionsSmul T.toRingedSpace L U ha.unit s
  refine ⟨y, ?_⟩
  change lower e U (a • (show Γ(L,U) from s.val)) = _
  rw [lower_smul]
  erw [hv, hw] at hbz
  exact hbz

theorem triple {W U V Z : T.Opens} (s : Generator L U) (t : Generator L V)
    (u : Generator L Z) (h : W ≤ U) (l : W ≤ V) (m : W ≤ Z) (a b c : Γ(T,W))
    (ha : a • resL (L := L) l t.val = resL (L := L) h s.val)
    (hb : b • resL (L := L) m u.val = resL (L := L) l t.val)
    (hc : c • resL (L := L) m u.val = resL (L := L) h s.val) :
    c = a*b := by
  apply (generator_bijective (narrow m u)).1
  change c • resL (L := L) m u.val = (a*b) • resL (L := L) m u.val
  erw [mul_smul, hb, ha, hc]

theorem restrict_transition (s : Generator L U) (t : Generator L V)
    (a : Γ(T,U ⊓ V)) (ha : a • resL (L := L) inf_le_right t.val =
      resL (L := L) inf_le_left s.val) (l : W ≤ U ⊓ V) :
    restrict l a • resL (L := L) (l.trans inf_le_right) t.val =
      resL (L := L) (l.trans inf_le_left) s.val := by
  erw [← resL_resL (L := L) l inf_le_right t.val, ← resL_smul (L := L), ha, resL_resL (L := L)]

end HartshorneC.Ratios

module

public import HartshorneC.IncidencePrimeCurveFrames

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory
open Stacks.Divisors

namespace HartshorneC.PrimeCurveTwist

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory

variable {X : Scheme} {U V : X.Opens} {H M : X.Modules}

namespace Frame

/-- Local equation of a section of a tensor power in the indicated frame. -/
def weightEquation (h : Frame H U) {d : ℕ} (a : Γ(WeightModule H d, ⊤)) : Γ(X, U) :=
  (h.weight d).coord ((WeightModule H d).presheaf.map (homOfLE le_top).op a)

/-- Local equation of a section of a twisted module. -/
def formEquation (m : Frame M U) (h : Frame H U) {d : ℕ} (a : Γ(FormModule H M d, ⊤)) :
    Γ(X, U) :=
  (m.form h d).coord ((FormModule H M d).presheaf.map (homOfLE le_top).op a)

theorem weightEquation_pow (h : Frame H U) {d : ℕ} (a : Γ(WeightModule H d, ⊤)) (e : ℕ) :
    h.weightEquation (powWeight H a e) = h.weightEquation a ^ e := by
  unfold weightEquation
  rw [powWeight_res]
  generalize hs : (WeightModule H d).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op a = s
  let r := (h.weight d).coord s
  have hr : r • (h.weight d).generator = s := (h.weight d).coord_smul s
  change (h.weight (d * e)).coord (powWeight H s e) = r ^ e
  rw [← hr, powWeight_smul]
  have he : powWeight H (h.weight d).generator e = (h.weight (d * e)).generator := by
    rw [weight_section, weight_section, powWeight_framePower]
  rw [he]
  exact (h.weight (d * e)).coord_of_smul _

theorem formEquation_smul (m : Frame M U) (h : Frame H U) {d e : ℕ}
    (a : Γ(FormModule H M d, ⊤)) (b : Γ(WeightModule H e, ⊤)) :
    m.formEquation h (smulForm H M a b) = m.formEquation h a * h.weightEquation b := by
  unfold formEquation weightEquation
  rw [smulForm_res]
  generalize hs : (FormModule H M d).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op a = s
  generalize ht : (WeightModule H e).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op b = t
  let r := (m.form h d).coord s
  let q := (h.weight e).coord t
  have hr : r • (m.form h d).generator = s := (m.form h d).coord_smul s
  have hq : q • (h.weight e).generator = t := (h.weight e).coord_smul t
  change (m.form h (d + e)).coord (smulForm H M s t) = r * q
  rw [← hr, ← hq, smulForm_smul]
  have he : smulForm H M (m.form h d).generator (h.weight e).generator =
      (m.form h (d + e)).generator := by
    simp only [weight_section, form_section, smulForm_frame]
  rw [he]
  exact (m.form h (d + e)).coord_of_smul _

theorem formEquation_add (m : Frame M U) (h : Frame H U) {d : ℕ}
    (a b : Γ(FormModule H M d, ⊤)) :
    m.formEquation h (a + b) = m.formEquation h a + m.formEquation h b := by
  unfold formEquation
  simp only [map_add]

theorem formEquation_zero (m : Frame M U) (h : Frame H U) {d : ℕ} :
    m.formEquation h (0 : Γ(FormModule H M d, ⊤)) = 0 := by
  unfold formEquation
  simp only [map_zero]

theorem eq_of_section_eq {L : X.Modules} {a b : Frame L U} (h : a.generator = b.generator) :
    a = b := by
  cases a
  cases b
  cases h
  rfl

theorem weight_res_section (h : Frame H U) (i : V ⟶ U) (d : ℕ) :
    ((h.weight d).res i).generator = ((h.res i).weight d).generator := by
  change (WeightModule H d).presheaf.map i.op (h.weight d).generator = _
  simp only [weight_section, framePower_res, Frame.res]

theorem form_res_section (m : Frame M U) (h : Frame H U) (i : V ⟶ U) (d : ℕ) :
    ((m.form h d).res i).generator = ((m.res i).form (h.res i) d).generator := by
  change (FormModule H M d).presheaf.map i.op (m.form h d).generator = _
  simp only [form_section, framePower_res, product_res, Frame.res]

theorem weightEquation_res (h : Frame H U) (i : V ⟶ U) {d : ℕ}
    (a : Γ(WeightModule H d, ⊤)) :
    X.presheaf.map i.op (h.weightEquation a) = (h.res i).weightEquation a := by
  have he : (h.weight d).res i = (h.res i).weight d :=
    eq_of_section_eq (h.weight_res_section i d)
  unfold weightEquation
  rw [← coord_res, he]
  congr 1
  rw [← ConcreteCategory.comp_apply, ← (WeightModule H d).presheaf.map_comp]
  rfl

theorem formEquation_res (m : Frame M U) (h : Frame H U) (i : V ⟶ U) {d : ℕ}
    (a : Γ(FormModule H M d, ⊤)) :
    X.presheaf.map i.op (m.formEquation h a) = (m.res i).formEquation (h.res i) a := by
  have he : (m.form h d).res i = (m.res i).form (h.res i) d :=
    eq_of_section_eq (m.form_res_section h i d)
  unfold formEquation
  rw [← coord_res, he]
  congr 1
  rw [← ConcreteCategory.comp_apply, ← (FormModule H M d).presheaf.map_comp]
  rfl

theorem formEquation_change (m m' : Frame M U) (h h' : Frame H U) {d : ℕ}
    (a : Γ(FormModule H M d, ⊤)) :
    m.formEquation h a = (m'.formEquation h' a) *
      (m.coord m'.generator * (h.coord h'.generator) ^ d) := by
  unfold formEquation
  generalize (FormModule H M d).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op a = s
  let b := m.form h d
  let b' := m'.form h' d
  let r := m.coord m'.generator * (h.coord h'.generator) ^ d
  have hbb : b'.generator = r • b.generator := by
    change (m'.form h' d).generator = r • (m.form h d).generator
    simp only [form_section]
    nth_rw 1 [← m.coord_smul m'.generator, ← h.coord_smul h'.generator]
    rw [framePower_smul, product_smul]
  change b.coord s = b'.coord s * r
  calc
    b.coord s = b.coord (b'.coord s • b'.generator) := congrArg b.coord (b'.coord_smul s).symm
    _ = b'.coord s * r := by rw [hbb, ← mul_smul, coord_of_smul]

end Frame

end HartshorneC.PrimeCurveTwist

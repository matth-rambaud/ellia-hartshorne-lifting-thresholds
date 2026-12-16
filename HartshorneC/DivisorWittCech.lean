module

public import HartshorneC.CechVanishing

/-! A degree-one Čech discrepancy determines a class in
`Ext¹(𝒪, F)` by the connecting map of an injective embedding of `F`.
The comparison is natural in `F`, and its kernel consists precisely of
Čech coboundaries on the given cover. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open TopologicalSpace Opposite

namespace HartshorneC.Cech

universe u

variable {X : Scheme.{u}} {F G I I' : X.Modules}

abbrev cokernelSequence (j : F ⟶ I) : ShortComplex X.Modules :=
  ShortComplex.mk j (cokernel.π j) (cokernel.condition j)

theorem cokernelSequence_exact (j : F ⟶ I) [Mono j] :
    (cokernelSequence j).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel j))
    (inferInstanceAs (Mono j)) (inferInstanceAs (Epi (cokernel.π j)))

private def unitHomEquivTopAdd (F : X.Modules) :
    (sections (X := X) ⊤).obj F ≃+ (X.unitModule ⟶ F) :=
  AddEquiv.symm { __ := (Scheme.Modules.unitHomEquivTop F).symm
                  map_add' := fun _ _ => rfl }

/-- The connecting map of the cokernel of a monomorphism, on global sections. -/
def cokernelBoundary (j : F ⟶ I) [Mono j] :
    (sections (X := X) ⊤).obj (cokernel j) →+ Ext.{u} X.unitModule F 1 where
  toFun s := (Ext.mk₀ (Scheme.Modules.unitHomEquivTop (cokernel j) s)).comp
    (cokernelSequence_exact j).extClass (zero_add 1)
  map_zero' := by
    change (Ext.mk₀ (unitHomEquivTopAdd (cokernel j) 0)).comp _ _ = 0
    rw [map_zero, Ext.mk₀_zero, Ext.zero_comp]
  map_add' s t := by
    change (Ext.mk₀ (unitHomEquivTopAdd _ (s + t))).comp _ _ =
      (Ext.mk₀ (unitHomEquivTopAdd _ s)).comp _ _ + (Ext.mk₀ (unitHomEquivTopAdd _ t)).comp _ _
    rw [map_add, Ext.mk₀_add, Ext.add_comp]

/-- A section of a cokernel has zero boundary exactly when it lifts globally. -/
theorem cokernelBoundary_eq_zero_iff (j : F ⟶ I) [Mono j]
    (s : (sections (X := X) ⊤).obj (cokernel j)) :
    cokernelBoundary j s = 0 ↔
      ∃ t : (sections (X := X) ⊤).obj I, (sections ⊤).map (cokernel.π j) t = s := by
  constructor
  · intro hs
    obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₃ X.unitModule (cokernelSequence_exact j)
      (Ext.mk₀ (Scheme.Modules.unitHomEquivTop (cokernel j) s)) (zero_add 1) hs
    obtain ⟨w, hw⟩ := (Ext.mk₀_bijective _ _).surjective b
    obtain ⟨t, ht⟩ := (Scheme.Modules.unitHomEquivTop I).surjective w
    refine ⟨t, (Scheme.Modules.unitHomEquivTop (cokernel j)).injective ?_⟩
    refine (unitHom_natural (cokernel.π j) t).symm.trans ?_
    rw [ht]
    apply (Ext.mk₀_bijective _ _).injective
    rw [← Ext.mk₀_comp_mk₀, hw]
    exact hb
  · rintro ⟨t, rfl⟩
    change (Ext.mk₀ (Scheme.Modules.unitHomEquivTop (cokernel j)
      ((sections ⊤).map (cokernel.π j) t))).comp (cokernelSequence_exact j).extClass (zero_add 1) = 0
    rw [← unitHom_natural, ← Ext.mk₀_comp_mk₀_assoc, (cokernelSequence_exact j).comp_extClass,
      Ext.comp_zero]

variable {J : Type u} (V : J → X.Opens)

/-- A cocycle realized as differences after a monomorphism, with the local
lifts' common image in its cokernel. -/
structure CocycleRealization (j : F ⟶ I) (q : ∀ a b, (sections (V a ⊓ V b)).obj F) where
  lift : ∀ a, (sections (V a)).obj I
  diff_lift : ∀ a b, diff V lift a b = (sections _).map j (q a b)
  quotientSection : (sections (X := X) ⊤).obj (cokernel j)
  quotient_restrict : ∀ a, (res (le_top : V a ≤ ⊤)).app _ quotientSection =
    (sections (V a)).map (cokernel.π j) (lift a)

/-- A cocycle has a realization after embedding the coefficient sheaf in
an injective sheaf. This uses degree-one acyclicity of a flasque sheaf on
an arbitrary open cover. -/
theorem nonempty_cocycleRealization (hV : ⊤ ≤ iSup V) {j : F ⟶ I} [Injective I] [Mono j]
    (q : ∀ a b, (sections (V a ⊓ V b)).obj F) (hq : Cocycle V F q) :
    Nonempty (CocycleRealization V j q) := by
  obtain ⟨w, hw⟩ := @exists_primitive _ _ X.ringCatSheaf F I ‹Injective I› j _ V q hq
  have hw' : ∀ a b, diff V w a b = (sections _).map j (q a b) := fun a b => (hw a b).symm
  obtain ⟨s, hs⟩ := glue_mod_mono V hV j w q hw'
  exact ⟨⟨w, hw', s, hs⟩⟩

variable {V}

/-- The degree-one Ext class of a cocycle realization. -/
def CocycleRealization.extClass {j : F ⟶ I} [Mono j] {q}
    (r : CocycleRealization V j q) : Ext.{u} X.unitModule F 1 :=
  cokernelBoundary j r.quotientSection

private theorem diff_sub (w t : ∀ a, (sections (V a)).obj I) (a b : J) :
    diff V (fun i => w i - t i) a b = diff V w a b - diff V t a b := by
  simp only [diff, map_sub]
  abel

/-- The class vanishes exactly when the original discrepancy can be
corrected by local sections on the same cover. -/
theorem CocycleRealization.extClass_eq_zero_iff {j : F ⟶ I} [Mono j] {q}
    (r : CocycleRealization V j q) (hV : ⊤ ≤ iSup V) : r.extClass = 0 ↔
      ∃ η : ∀ a, (sections (V a)).obj F, ∀ a b, diff V η a b = q a b := by
  rw [CocycleRealization.extClass, cokernelBoundary_eq_zero_iff j]
  constructor
  · rintro ⟨t, ht⟩
    let t' (a : J) := (res (le_top : V a ≤ ⊤)).app I t
    have hlift (a : J) : ∃ η : (sections (V a)).obj F,
        (sections _).map j η = r.lift a - t' a := by
      apply kernel_lift
      change (sections (V a)).map (cokernel.π j) (r.lift a -
        (res (le_top : V a ≤ ⊤)).app I t) = 0
      rw [map_sub, ← r.quotient_restrict, ← res_map, ht, sub_self]
    choose η hη using hlift
    refine ⟨η, fun a b => ?_⟩
    apply mono_sections j
    rw [← diff_map, ← r.diff_lift]
    simp only [hη, diff_sub]
    have he : diff V t' a b = 0 := by
      apply sub_eq_zero.mpr
      exact (secRestrict_app_comp X.ringCatSheaf inf_le_left le_top _ t).trans
        (secRestrict_app_comp X.ringCatSheaf inf_le_right le_top _ t).symm
    rw [he, sub_zero]
  · rintro ⟨η, hη⟩
    let corrected (a : J) := r.lift a - (sections (V a)).map j (η a)
    have hd (a b : J) : diff V corrected a b = 0 := by
      dsimp only [corrected]
      rw [diff_sub, diff_map, hη, r.diff_lift, sub_self]
    obtain ⟨s, hs⟩ := glue V hV corrected hd
    refine ⟨s, eq_global V hV _ _ fun a => ?_⟩
    rw [res_map, hs, r.quotient_restrict]
    dsimp only [corrected]
    rw [map_sub, ← ConcreteCategory.comp_apply, ← Functor.map_comp, cokernel.condition]
    exact sub_zero _

/-- The class does not depend on the choice of local lifts for a fixed
monomorphism. -/
theorem CocycleRealization.extClass_eq {j : F ⟶ I} [Mono j] {q}
    (r s : CocycleRealization V j q) (hV : ⊤ ≤ iSup V) : r.extClass = s.extClass := by
  have hd (a b : J) : diff V (fun i => r.lift i - s.lift i) a b = 0 := by
    rw [diff_sub, r.diff_lift, s.diff_lift, sub_self]
  obtain ⟨t, ht⟩ := glue V hV _ hd
  have hsection : (sections (X := X) ⊤).map (cokernel.π j) t = r.quotientSection - s.quotientSection := by
    apply eq_global V hV
    intro a
    rw [res_map, ht, map_sub, map_sub, r.quotient_restrict, s.quotient_restrict]
  have hz := (cokernelBoundary_eq_zero_iff j _).mpr ⟨t, hsection⟩
  change cokernelBoundary j _ = cokernelBoundary j _
  exact sub_eq_zero.mp (by simpa only [map_sub] using hz)

/-- Send a discrepancy to another coefficient sheaf on the same cover. -/
def mapCocycle (f : F ⟶ G) (q : ∀ a b, (sections (V a ⊓ V b)).obj F) :
    ∀ a b, (sections (V a ⊓ V b)).obj G :=
  fun a b => (sections _).map f (q a b)

theorem cocycle_map (f : F ⟶ G) {q} (hq : Cocycle V F q) : Cocycle V G (mapCocycle f q) := by
  intro a b c
  simp only [mapCocycle, res_map, ← map_add]
  exact congrArg (fun s => (sections (V a ⊓ V b ⊓ V c)).map f s) (hq a b c)

/-- The diagram of cokernel sequences associated to a commuting square. -/
def cokernelSequenceMap (j : F ⟶ I) (j' : G ⟶ I') (f : F ⟶ G) (g : I ⟶ I')
    (h : j ≫ g = f ≫ j') : cokernelSequence j ⟶ cokernelSequence j' where
  τ₁ := f
  τ₂ := g
  τ₃ := cokernel.map j j' f g h.symm
  comm₁₂ := h.symm
  comm₂₃ := by simp

/-- A commuting square carries a realization to a realization of the
coefficientwise image of the discrepancy. -/
def CocycleRealization.map {j : F ⟶ I} {j' : G ⟶ I'} {q} (r : CocycleRealization V j q)
    (f : F ⟶ G) (g : I ⟶ I') (h : j ≫ g = f ≫ j') :
    CocycleRealization V j' (mapCocycle f q) where
  lift a := (sections (V a)).map g (r.lift a)
  diff_lift a b := by
    rw [diff_map, r.diff_lift, ← ConcreteCategory.comp_apply, ← Functor.map_comp, h,
      Functor.map_comp, ConcreteCategory.comp_apply]
    rfl
  quotientSection := (sections ⊤).map (cokernelSequenceMap j j' f g h).τ₃ r.quotientSection
  quotient_restrict a := by
    have hπ := (cokernelSequenceMap j j' f g h).comm₂₃.symm
    change cokernel.π j ≫ (cokernelSequenceMap j j' f g h).τ₃ = g ≫ cokernel.π j' at hπ
    rw [res_map, r.quotient_restrict, ← ConcreteCategory.comp_apply, ← Functor.map_comp, hπ,
      Functor.map_comp, ConcreteCategory.comp_apply]

/-- The Čech-to-Ext comparison follows the actual coefficient morphism. -/
theorem CocycleRealization.extClass_map {j : F ⟶ I} {j' : G ⟶ I'} [Mono j] [Mono j'] {q}
    (r : CocycleRealization V j q) (f : F ⟶ G) (g : I ⟶ I') (h : j ≫ g = f ≫ j') :
    (r.map f g h).extClass = r.extClass.comp (Ext.mk₀ f) (add_zero 1) := by
  let φ := cokernelSequenceMap j j' f g h
  change (Ext.mk₀ (Scheme.Modules.unitHomEquivTop (cokernel j')
    ((sections ⊤).map φ.τ₃ r.quotientSection))).comp (cokernelSequence_exact j').extClass (zero_add 1) =
    ((Ext.mk₀ (Scheme.Modules.unitHomEquivTop (cokernel j) r.quotientSection)).comp
      (cokernelSequence_exact j).extClass (zero_add 1)).comp (Ext.mk₀ φ.τ₁) (add_zero 1)
  rw [← unitHom_natural, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero,
    (cokernelSequence_exact j).extClass_naturality (cokernelSequence_exact j') φ,
    Ext.comp_assoc_of_second_deg_zero]

/-- The usual degree-one class of a cover cocycle, using the canonical
injective embedding and a choice of flasque primitive. -/
def cocycleClass (hV : ⊤ ≤ iSup V) {q} (hq : Cocycle V F q) : Ext.{u} X.unitModule F 1 :=
  (Classical.choice (nonempty_cocycleRealization V hV (j := Injective.ι F) q hq)).extClass

theorem cocycleClass_eq_zero_iff (hV : ⊤ ≤ iSup V) {q} (hq : Cocycle V F q) :
    cocycleClass hV hq = 0 ↔
      ∃ η : ∀ a, (sections (V a)).obj F, ∀ a b, diff V η a b = q a b :=
  (Classical.choice (nonempty_cocycleRealization V hV (j := Injective.ι F) q hq)).extClass_eq_zero_iff hV

/-- Taking the Čech class commutes with the map on degree-one sheaf
cohomology induced by a coefficient morphism. -/
theorem cocycleClass_map (hV : ⊤ ≤ iSup V) (f : F ⟶ G) {q} (hq : Cocycle V F q) :
    cocycleClass hV (cocycle_map f hq) = (cocycleClass hV hq).comp (Ext.mk₀ f) (add_zero 1) := by
  let j := Injective.ι F
  let j' := Injective.ι G
  let g := Injective.factorThru (f ≫ j') j
  have h : j ≫ g = f ≫ j' := Injective.comp_factorThru _ _
  let r := Classical.choice (nonempty_cocycleRealization V hV (j := j) q hq)
  let r' := Classical.choice (nonempty_cocycleRealization V hV (j := j') (mapCocycle f q) (cocycle_map f hq))
  exact (r'.extClass_eq (r.map f g h) hV).trans (r.extClass_map f g h)

#print axioms CocycleRealization.extClass_eq_zero_iff
#print axioms CocycleRealization.extClass_eq
#print axioms cocycleClass_map

end HartshorneC.Cech

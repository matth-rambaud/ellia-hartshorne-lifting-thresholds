module

public import HartshorneC.PinchLineIntersection
public import StacksFrontier.AlgebraicGeometry.BaseAdicFiltration.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.ProjectiveCohomology Stacks.BaseAdicFiltration

namespace HartshorneC

@[simp] theorem twoCutMap_left {B : Type} [CommRing B] (a b : B) : twoCutMap a b a = 0 := by
  let q := Ideal.Quotient.mk (Ideal.span ({a} : Set B))
  have ha : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self a)
  change Ideal.Quotient.mk (Ideal.span {q b}) (q a) = 0
  rw [ha, map_zero]

@[simp] theorem twoCutMap_right {B : Type} [CommRing B] (a b : B) : twoCutMap a b b = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

private theorem exists_factor_of_affine_appTop_ker_le
    {X Y Z : Scheme} [IsAffine Y] [IsAffine Z]
    (i : X ⟶ Y) [IsClosedImmersion i] (f : Z ⟶ Y)
    (h : RingHom.ker i.appTop.hom ≤ RingHom.ker f.appTop.hom) :
    ∃ g : Z ⟶ X, g ≫ i = f := by
  have : IsAffine X := isAffine_of_isAffineHom i
  have hi : Function.Surjective i.appTop.hom := i.app_surjective ⊤ (isAffineOpen_top Y)
  let r : Γ(X, ⊤) →+* Γ(Z, ⊤) := i.appTop.hom.liftOfSurjective hi ⟨f.appTop.hom, h⟩
  have hr : i.appTop ≫ CommRingCat.ofHom r = f.appTop :=
    CommRingCat.hom_ext (RingHom.liftOfSurjective_comp i.appTop.hom hi ⟨f.appTop.hom, h⟩)
  refine ⟨Z.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom r) ≫ X.isoSpec.inv, ?_⟩
  calc
    _ = Z.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom r) ≫ Spec.map i.appTop ≫
        Y.isoSpec.inv := by
      simp only [Category.assoc, ← Scheme.isoSpec_inv_naturality i]
    _ = Z.isoSpec.hom ≫ Spec.map f.appTop ≫ Y.isoSpec.inv := by
      rw [← Spec.map_comp_assoc, hr]
    _ = f := by
      rw [Scheme.isoSpec_hom_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

private theorem ker_spec_map_appTop {B C : Type} [CommRing B] [CommRing C] (q : B →+* C) :
    RingHom.ker (Spec.map (CommRingCat.ofHom q)).appTop.hom =
      (RingHom.ker q).comap (Scheme.ΓSpecIso (.of B)).hom.hom := by
  let e := (Scheme.ΓSpecIso (.of C)).commRingCatIsoToRingEquiv
  have h := congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom q))
  change e.toRingHom.comp (Spec.map (CommRingCat.ofHom q)).appTop.hom =
    q.comp (Scheme.ΓSpecIso (.of B)).hom.hom at h
  calc
    _ = RingHom.ker (e.toRingHom.comp (Spec.map (CommRingCat.ofHom q)).appTop.hom) :=
      (RingHom.ker_equiv_comp _ e).symm
    _ = _ := by rw [h, RingHom.comap_ker]

/-- On an affine branch presented as a quotient by one equation, the kernel
on global sections is the corresponding principal ideal. -/
theorem affineBranch_ker_eq_of_iso_cut {B : Type} [CommRing B] {X : Scheme}
    (j : X ⟶ Spec (.of B)) (a : B)
    (e : X ≅ Spec (.of (B ⧸ Ideal.span ({a} : Set B))))
    (hj : j = e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {a})))) :
    RingHom.ker j.appTop.hom =
      (Ideal.span ({a} : Set B)).comap (Scheme.ΓSpecIso (.of B)).hom.hom := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {a})))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hker := Scheme.Hom.ker_comp_of_isIso e.hom
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {a}))))
  rw [← hj] at hker
  have : IsClosedImmersion j := hj ▸ inferInstanceAs (IsClosedImmersion
    (e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {a})))))
  have htop := congrArg (fun I : (Spec (.of B)).IdealSheafData =>
    I.ideal ⟨⊤, isAffineOpen_top _⟩) hker
  rw [Scheme.Hom.ker_apply, Scheme.Hom.ker_apply] at htop
  change RingHom.ker j.appTop.hom =
    RingHom.ker (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {a})))).appTop.hom
    at htop
  rwa [ker_spec_map_appTop, Ideal.mk_ker] at htop

/-- The affine spectrum of a surface chart lies over the base via the
canonical algebra structure on its ring of sections. -/
theorem affineOpen_fromSpec_comp_structure {A : Type} [CommRing A] {X : Scheme}
    (p : X ⟶ Spec (.of A)) (U : X.affineOpens) :
    letI := sectionsAlgebra p U.val
    U.property.fromSpec ≫ p = Spec.map (CommRingCat.ofHom (algebraMap A Γ(X, U.val))) := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec p (isAffineOpen_top (Spec (.of A)))
    U.property (show U.val ≤ p ⁻¹ᵁ ⊤ from le_top)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
  exact h.symm

/-- Pullback of a closed immersion to a spectrum can be tested using the
kernel of its map on global functions. When that kernel vanishes under the
chosen ring homomorphism, the corresponding point factors through the
closed immersion. -/
theorem exists_factor_through_closed_of_chart_ker_le
    {B C : Type} [CommRing B] [CommRing C] {X Y : Scheme}
    (i : X ⟶ Y) [IsClosedImmersion i] (w : Spec (.of B) ⟶ Y) (q : B →+* C)
    (h : RingHom.ker (pullback.snd i w).appTop.hom ≤
      (RingHom.ker q).comap (Scheme.ΓSpecIso (.of B)).hom.hom) :
    ∃ u : Spec (.of C) ⟶ X, u ≫ i = Spec.map (CommRingCat.ofHom q) ≫ w := by
  have hker : RingHom.ker (pullback.snd i w).appTop.hom ≤
      RingHom.ker (Spec.map (CommRingCat.ofHom q)).appTop.hom :=
    (ker_spec_map_appTop q).symm ▸ h
  obtain ⟨g, hg⟩ := exists_factor_of_affine_appTop_ker_le
    (pullback.snd i w) (Spec.map (CommRingCat.ofHom q)) hker
  refine ⟨g ≫ pullback.fst i w, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, hg]

namespace ProjectiveLineLift

/-- On a common affine chart of the ambient surface, regular branch cuts
with one rational point on the special fibre give a common section of the
two lifted lines. Each branch ideal is required to vanish modulo its
corresponding cut, as read on the pullback of that line to the chart. -/
theorem hasCommonSection_after_two_cuts_of_branchIdeals
    {R B K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing B] [Field K]
    (π : R) (hπ : Irreducible π) (n : ℕ)
    [Algebra (Trunc π n) B] [Module.Flat (Trunc π n) B]
    {red : Trunc π n →+* K} {L M : LineFrame K}
    (P : ProjectiveLineLift red L) (Q : ProjectiveLineLift red M) (a b : B)
    (ha : let t := algebraMap (Trunc π n) B (truncMap π n π)
      ∀ x : B, t ∣ a * x → t ∣ x)
    (hb : let t := algebraMap (Trunc π n) B (truncMap π n π)
      ∀ x : B, b * x ∈ Ideal.span ({a, t} : Set B) → x ∈ Ideal.span ({a, t} : Set B))
    (hne : ¬ twoCutBaseMap (Trunc π n) a b (truncMap π n π) ∣ 1)
    (hs : let φ := twoCutBaseMap (Trunc π n) a b
      Function.Surjective
        ((Ideal.Quotient.mk (Ideal.span {φ (truncMap π n π)})).comp φ))
    (w : Spec (.of B) ⟶ polynomialP3 (.of (Trunc π n)))
    (hw : w ≫ projModelToSpec (Trunc π n) 3 =
      Spec.map (CommRingCat.ofHom (algebraMap (Trunc π n) B)))
    (hP : RingHom.ker (pullback.snd P.inclusion w).appTop.hom ≤
      (Ideal.span ({a} : Set B)).comap (Scheme.ΓSpecIso (.of B)).hom.hom)
    (hQ : RingHom.ker (pullback.snd Q.inclusion w).appTop.hom ≤
      (Ideal.span ({b} : Set B)).comap (Scheme.ΓSpecIso (.of B)).hom.hom) :
    P.HasCommonSection Q := by
  let q := twoCutMap a b
  have ha' : Ideal.span ({a} : Set B) ≤ RingHom.ker q := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact twoCutMap_left a b
  have hb' : Ideal.span ({b} : Set B) ≤ RingHom.ker q := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact twoCutMap_right a b
  obtain ⟨u, hu⟩ := exists_factor_through_closed_of_chart_ker_le
    P.inclusion w q (hP.trans (Ideal.comap_mono ha'))
  obtain ⟨v, hv⟩ := exists_factor_through_closed_of_chart_ker_le
    Q.inclusion w q (hQ.trans (Ideal.comap_mono hb'))
  refine P.hasCommonSection_after_two_cuts π hπ n Q a b ha hb hne hs u v (hu.trans hv.symm) ?_
  rw [hu, Category.assoc, hw, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

/-- On an affine open of a flat surface, its ring of sections carries the
flat base algebra needed for the two-cut criterion. The two line lifts are
restricted to this chart by their pullbacks in projective space. -/
theorem hasCommonSection_on_affineOpen_of_branchIdeals
    {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    (π : R) (hπ : Irreducible π) (n : ℕ)
    {red : Trunc π n →+* K} {L M : LineFrame K}
    (P : ProjectiveLineLift red L) (Q : ProjectiveLineLift red M)
    {X : Scheme} (surface : X ⟶ polynomialP3 (.of (Trunc π n)))
    [Flat (surface ≫ projModelToSpec (Trunc π n) 3)] (U : X.affineOpens) :
    letI := sectionsAlgebra (surface ≫ projModelToSpec (Trunc π n) 3) U.val
    let w := U.property.fromSpec ≫ surface
    ∀ (a b : Γ(X, U.val)),
      (let t := algebraMap (Trunc π n) Γ(X, U.val) (truncMap π n π);
        ∀ x : Γ(X, U.val), t ∣ a * x → t ∣ x) →
      (let t := algebraMap (Trunc π n) Γ(X, U.val) (truncMap π n π);
        ∀ x : Γ(X, U.val), b * x ∈ Ideal.span ({a, t} : Set Γ(X, U.val)) →
          x ∈ Ideal.span ({a, t} : Set Γ(X, U.val))) →
      (¬ twoCutBaseMap (Trunc π n) a b (truncMap π n π) ∣ 1) →
      (let φ := twoCutBaseMap (Trunc π n) a b;
        Function.Surjective
          ((Ideal.Quotient.mk (Ideal.span {φ (truncMap π n π)})).comp φ)) →
      (RingHom.ker (pullback.snd P.inclusion w).appTop.hom ≤
        (Ideal.span {a}).comap (Scheme.ΓSpecIso (.of Γ(X, U.val))).hom.hom) →
      (RingHom.ker (pullback.snd Q.inclusion w).appTop.hom ≤
        (Ideal.span {b}).comap (Scheme.ΓSpecIso (.of Γ(X, U.val))).hom.hom) →
      P.HasCommonSection Q := by
  let := sectionsAlgebra (surface ≫ projModelToSpec (Trunc π n) 3) U.val
  have : Module.Flat (Trunc π n) Γ(X, U.val) :=
    flat_sections_of_flat (surface ≫ projModelToSpec (Trunc π n) 3) U
  dsimp only
  intro a b ha hb hne hs hP hQ
  have hw : (U.property.fromSpec ≫ surface) ≫ projModelToSpec (Trunc π n) 3 =
      Spec.map (CommRingCat.ofHom (algebraMap (Trunc π n) Γ(X, U.val))) := by
    rw [Category.assoc]
    exact affineOpen_fromSpec_comp_structure (surface ≫ projModelToSpec (Trunc π n) 3) U
  exact P.hasCommonSection_after_two_cuts_of_branchIdeals π hπ n Q a b ha hb hne hs
    (U.property.fromSpec ≫ surface) hw hP hQ

#print axioms hasCommonSection_on_affineOpen_of_branchIdeals

end ProjectiveLineLift

end HartshorneC

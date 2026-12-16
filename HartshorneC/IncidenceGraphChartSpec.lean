module

public import HartshorneC.IncidenceGraphChartAlgebra
public import HartshorneC.IncidenceGraphChartOpen

/-! Product charts presented by the spectra of explicit tensor products. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HartshorneC.OddGraph (graph graph_fst graph_snd isClosedImmersion_graph)
open scoped TensorProduct

namespace HartshorneC.IncidenceGraphChart

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- The categorical ring map of a structure algebra. -/
abbrev algMap (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] :
    CommRingCat.of R ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap R A)

/-- The inclusion of the left factor into the ring of the product chart. -/
abbrev leftMap (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] : CommRingCat.of A ⟶ CommRingCat.of (A ⊗[R] B) :=
  CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom

/-- The inclusion of the right factor into the ring of the product chart. -/
abbrev rightMap (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] : CommRingCat.of B ⟶ CommRingCat.of (A ⊗[R] B) :=
  CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom

/-- Evaluation on the graph of `Spec.map g`. -/
def tensorGraphEval (g : CommRingCat.of B ⟶ CommRingCat.of A)
    (hg : algMap R B ≫ g = algMap R A) : CommRingCat.of (A ⊗[R] B) ⟶ CommRingCat.of A :=
  (CommRingCat.isPushout_tensorProduct R A B).desc (𝟙 _) g (by rw [Category.comp_id, hg])

@[reassoc (attr := simp)]
theorem leftMap_tensorGraphEval (g : CommRingCat.of B ⟶ CommRingCat.of A) (hg) :
    leftMap R A B ≫ tensorGraphEval g hg = 𝟙 _ :=
  (CommRingCat.isPushout_tensorProduct R A B).inl_desc _ _ _

@[reassoc (attr := simp)]
theorem rightMap_tensorGraphEval (g : CommRingCat.of B ⟶ CommRingCat.of A) (hg) :
    rightMap R A B ≫ tensorGraphEval g hg = g :=
  (CommRingCat.isPushout_tensorProduct R A B).inr_desc _ _ _

/-- The affine graph kernel in the tensor product presentation. -/
theorem ker_tensorGraphEval (g : CommRingCat.of B ⟶ CommRingCat.of A) (hg)
    {ι : Type v} (z : ι → B)
    (hgen : ∀ {T : CommRingCat.{u}} {f₁ f₂ : CommRingCat.of B ⟶ T},
      algMap R B ≫ f₁ = algMap R B ≫ f₂ → (∀ n, f₁ (z n) = f₂ (z n)) → f₁ = f₂) :
    RingHom.ker (tensorGraphEval g hg).hom =
      Ideal.span (Set.range fun n => rightMap R A B (z n) - leftMap R A B (g (z n))) :=
  ker_graphEval (CommRingCat.isPushout_tensorProduct R A B) g (tensorGraphEval g hg)
    (leftMap_tensorGraphEval g hg) (rightMap_tensorGraphEval g hg) z hgen

variable {X Y : Scheme.{u}} (x : X ⟶ Spec (.of R)) (y : Y ⟶ Spec (.of R))
  (i : Spec (.of A) ⟶ X) (j : Spec (.of B) ⟶ Y)
  (hi : i ≫ x = Spec.map (algMap R A)) (hj : j ≫ y = Spec.map (algMap R B))

/-- The isomorphism identifying the product of chart domains with the tensor product spectrum. -/
def productSpecChartIso : pullback (i ≫ x) (j ≫ y) ≅ Spec (.of (A ⊗[R] B)) :=
  pullback.congrHom hi hj ≪≫ pullbackSpecIso R A B

/-- The open immersion of a tensor-product spectrum into the product. -/
def productSpecChart : Spec (.of (A ⊗[R] B)) ⟶ pullback x y :=
  (productSpecChartIso x y i j hi hj).inv ≫ productChartMap x y i j

instance [IsOpenImmersion i] [IsOpenImmersion j] : IsOpenImmersion (productSpecChart x y i j hi hj) := by
  unfold productSpecChart
  infer_instance

@[reassoc (attr := simp)]
theorem productSpecChartIso_inv_fst :
    (productSpecChartIso x y i j hi hj).inv ≫ pullback.fst (i ≫ x) (j ≫ y) =
      Spec.map (leftMap R A B) := by
  simp [productSpecChartIso, pullback.congrHom_inv]

@[reassoc (attr := simp)]
theorem productSpecChartIso_inv_snd :
    (productSpecChartIso x y i j hi hj).inv ≫ pullback.snd (i ≫ x) (j ≫ y) =
      Spec.map (rightMap R A B) := by
  simp [productSpecChartIso, pullback.congrHom_inv]; rfl

@[reassoc (attr := simp)]
theorem productSpecChart_fst : productSpecChart x y i j hi hj ≫ pullback.fst x y =
    Spec.map (leftMap R A B) ≫ i := by simp [productSpecChart]

@[reassoc (attr := simp)]
theorem productSpecChart_snd : productSpecChart x y i j hi hj ≫ pullback.snd x y =
    Spec.map (rightMap R A B) ≫ j := by simp [productSpecChart]

/-- The affine chart on the ambient product defined by the tensor-product spectrum. -/
def productSpecOpen [IsOpenImmersion i] [IsOpenImmersion j] : (pullback x y).affineOpens :=
  ⟨productSpecChart x y i j hi hj ''ᵁ ⊤,
    (isAffineOpen_top _).image_of_isOpenImmersion _⟩

/-- The product chart open is the intersection of the inverse images of its two factors. -/
theorem productSpecOpen_eq_inf [IsOpenImmersion i] [IsOpenImmersion j] :
    (productSpecOpen x y i j hi hj).val =
      (pullback.fst x y ⁻¹ᵁ i.opensRange) ⊓ (pullback.snd x y ⁻¹ᵁ j.opensRange) := by
  change productSpecChart x y i j hi hj ''ᵁ ⊤ = _
  rw [Scheme.Hom.image_top_eq_opensRange]
  unfold productSpecChart
  rw [Scheme.Hom.opensRange_comp_of_isIso, productChartMap_opensRange]

/-- Sections on the affine chart are the coordinate tensor product. -/
def productSpecRingIso [IsOpenImmersion i] [IsOpenImmersion j] :
    Γ(pullback x y, (productSpecOpen x y i j hi hj).val) ≅ CommRingCat.of (A ⊗[R] B) :=
  (productSpecChart x y i j hi hj).appIso ⊤ ≪≫ Scheme.ΓSpecIso _

section Graph

variable {f : X ⟶ Y} (hf : f ≫ y = x) (g : CommRingCat.of B ⟶ CommRingCat.of A)
  (hg : algMap R B ≫ g = algMap R A) (hcomp : Spec.map g ≫ j = i ≫ f)

include hi hj hg in
private theorem specMap_projection : Spec.map g ≫ (j ≫ y) = i ≫ x := by
  rw [hj, hi, ← Spec.map_comp, hg]

private theorem specMap_tensorGraphEval_comp_iso :
    Spec.map (tensorGraphEval g hg) ≫ (productSpecChartIso x y i j hi hj).inv =
      graph (Spec.map g) (specMap_projection x y i j hi hj g hg) := by
  apply pullback.hom_ext
  · rw [Category.assoc, productSpecChartIso_inv_fst, ← Spec.map_comp,
      leftMap_tensorGraphEval, Spec.map_id, graph_fst]
  · rw [Category.assoc, productSpecChartIso_inv_snd, ← Spec.map_comp,
      rightMap_tensorGraphEval, graph_snd]

include hcomp in
/-- The specialization of a graph to its tensor-product chart is the spectrum of evaluation. -/
theorem comap_graph_ker_productSpecChart [IsSeparated y] [IsOpenImmersion i] [IsOpenImmersion j] :
    (graph f hf).ker.comap (productSpecChart x y i j hi hj) =
      (Spec.map (tensorGraphEval g hg)).ker := by
  have : IsClosedImmersion (graph f hf) := isClosedImmersion_graph f hf
  let E := productSpecChartIso x y i j hi hj
  have hsq := isPullback_graph_productChartMap x y i j hf
    (specMap_projection x y i j hi hj g hg) hcomp
  have hsq' : IsPullback (Spec.map (tensorGraphEval g hg)) i
      (productSpecChart x y i j hi hj) (graph f hf) :=
    hsq.of_iso (Iso.refl _) E (Iso.refl _) (Iso.refl _)
      (by rw [Iso.refl_hom, Category.id_comp,
        ← specMap_tensorGraphEval_comp_iso x y i j hi hj g hg,
        Category.assoc, Iso.inv_hom_id, Category.comp_id])
      (by simp) (by simp [productSpecChart, E]) (by simp)
  rw [← hsq'.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]
  exact (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion _ _).symm

private theorem ker_specMap_ideal_top {C D : CommRingCat.{u}} (q : C ⟶ D) :
    (Spec.map q).ker.ideal ⟨⊤, isAffineOpen_top _⟩ =
      (RingHom.ker q.hom).comap (Scheme.ΓSpecIso C).hom.hom := by
  rw [Scheme.Hom.ker_apply, ← Scheme.Hom.appTop]
  ext c
  change (Spec.map q).appTop c = 0 ↔ q ((Scheme.ΓSpecIso C).hom c) = 0
  have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality q) c
  change (Scheme.ΓSpecIso D).hom ((Spec.map q).appTop c) = q ((Scheme.ΓSpecIso C).hom c) at h
  rw [← h]
  exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso D).hom).1).symm

include hcomp in
/-- The ideal on the actual affine open is obtained by transporting the evaluation kernel
through the chart's ring isomorphism. -/
theorem graph_ideal_productSpecOpen [IsSeparated y] [IsOpenImmersion i] [IsOpenImmersion j] :
    (graph f hf).ker.ideal (productSpecOpen x y i j hi hj) =
      (RingHom.ker (tensorGraphEval g hg).hom).comap (productSpecRingIso x y i j hi hj).hom.hom := by
  let t := productSpecChart x y i j hi hj
  have h := congrArg (fun I : (Spec (.of (A ⊗[R] B))).IdealSheafData =>
    I.ideal ⟨⊤, isAffineOpen_top _⟩) (comap_graph_ker_productSpecChart x y i j hi hj hf g hg hcomp)
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, ker_specMap_ideal_top] at h
  have h' := congrArg (Ideal.comap (t.appIso ⊤).hom.hom) h
  change ((graph f hf).ker.ideal (productSpecOpen x y i j hi hj)).comap
      ((t.appIso ⊤).inv.hom.comp (t.appIso ⊤).hom.hom) =
    (RingHom.ker (tensorGraphEval g hg).hom).comap
      ((Scheme.ΓSpecIso (.of (A ⊗[R] B))).hom.hom.comp (t.appIso ⊤).hom.hom) at h'
  rw [← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id, Ideal.comap_id] at h'
  exact h'

include hcomp hg in
/-- The ideal on the actual affine chart is generated by the transported coordinate
differences of the graph evaluation. -/
theorem graph_ideal_productSpecOpen_eq_span [IsSeparated y] [IsOpenImmersion i] [IsOpenImmersion j]
    {ι : Type v} (z : ι → B)
    (hgen : ∀ {T : CommRingCat.{u}} {f₁ f₂ : CommRingCat.of B ⟶ T},
      algMap R B ≫ f₁ = algMap R B ≫ f₂ → (∀ n, f₁ (z n) = f₂ (z n)) → f₁ = f₂) :
    (graph f hf).ker.ideal (productSpecOpen x y i j hi hj) = Ideal.span (Set.range fun n =>
      (productSpecRingIso x y i j hi hj).inv (rightMap R A B (z n) - leftMap R A B (g (z n)))) := by
  rw [graph_ideal_productSpecOpen x y i j hi hj hf g hg hcomp, ker_tensorGraphEval g hg z hgen]
  let e := (productSpecRingIso x y i j hi hj).commRingCatIsoToRingEquiv
  let s : Set (A ⊗[R] B) := Set.range fun n => rightMap R A B (z n) - leftMap R A B (g (z n))
  change (Ideal.span s).comap e.toRingHom = Ideal.span (Set.range fun n =>
    e.symm (rightMap R A B (z n) - leftMap R A B (g (z n))))
  calc
    _ = Ideal.map e.symm.toRingHom (Ideal.span s) := (Ideal.map_symm e).symm
    _ = _ := by
      rw [Ideal.map_span]
      congr 1
      ext w
      constructor
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, rfl⟩
      · rintro ⟨n, rfl⟩
        exact ⟨_, ⟨n, rfl⟩, rfl⟩

end Graph

#print axioms graph_ideal_productSpecOpen_eq_span

end HartshorneC.IncidenceGraphChart

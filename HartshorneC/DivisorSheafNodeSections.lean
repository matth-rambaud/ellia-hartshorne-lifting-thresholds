module

public import HartshorneC.DivisorSheafEvaluation
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import StacksFrontier.AlgebraicGeometry.Cohomology.GlobalGeneration.Stalks
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FiniteTypeKernel

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace HartshorneC.BranchSheaf

universe u v

variable {k : Type u} [Field k] {X : Scheme.{u}} {structureMap : X ⟶ Spec (.of k)}
variable {A B M P : X.Modules} {a : A ⟶ M} {b : B ⟶ M}
variable [Mono a] [Mono b] {p : X}

/-- The coordinate of a rational node identifies its quotient ring with
the field, as witnessed by the injective residue map. -/
def FramedNode.quotientResidue (N : FramedNode structureMap a b p) :
    (X.presheaf.stalk p ⧸ Ideal.span ({N.x, N.y} : Set (X.presheaf.stalk p))) →+* k :=
  Ideal.Quotient.lift _ N.residue (fun _ hr =>
    RingHom.mem_ker.mp (N.residueKernel.symm ▸ hr))

omit [Mono a] [Mono b] in
theorem FramedNode.quotientResidue_injective (N : FramedNode structureMap a b p) :
    Function.Injective N.quotientResidue := by
  apply (injective_iff_map_eq_zero _).mpr
  intro r hr
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [← N.residueKernel]
  exact hr

/-- Evaluate a morphism to the node module on a generator of its source on
the stalk. For the structural unit this is evaluation of a section. -/
def FramedNode.sectionValue (N : FramedNode structureMap a b p)
    (eP : (stalkFunctor X p).obj P ≅ ModuleCat.of (X.presheaf.stalk p) (X.presheaf.stalk p))
    (s : P ⟶ node a b) : k :=
  N.quotientResidue (N.comparison.rightIso.hom
    ((stalkFunctor X p).map s (eP.inv (1 : X.presheaf.stalk p))))

/-- The linear evaluation of sections at the chosen framed rational nodes. -/
def nodeSectionEvaluation
    {ι : Type v} (point : ι → X) (frames : ∀ i, FramedNode structureMap a b (point i))
    (eP : ∀ i, (stalkFunctor X (point i)).obj P ≅
      ModuleCat.of (X.presheaf.stalk (point i)) (X.presheaf.stalk (point i))) :
    letI := baseLinear structureMap
    (P ⟶ node a b) →ₗ[k] (ι → k) := by
  let := baseLinear structureMap
  change (P ⟶ node a b) →ₗ[k] (ι → k)
  refine
    { toFun := fun s i => (frames i).sectionValue (eP i) s
      map_add' := ?_
      map_smul' := ?_ }
  · intro s t
    funext i
    let N := frames i
    let G := stalkFunctor X (point i)
    let v : G.obj P := (eP i).inv (1 : X.presheaf.stalk (point i))
    let j := N.comparison.rightIso.hom
    change N.quotientResidue (j (G.map (s + t) v)) =
      N.quotientResidue (j (G.map s v)) + N.quotientResidue (j (G.map t v))
    rw [Functor.map_add]
    change N.quotientResidue (j.hom (G.map s v + G.map t v)) = _
    rw [map_add, map_add]
  · intro r s
    funext i
    let N := frames i
    let G := stalkFunctor X (point i)
    let v : G.obj P := (eP i).inv (1 : X.presheaf.stalk (point i))
    let j := N.comparison.rightIso.hom
    change N.quotientResidue (j (G.map (r • s) v)) = r * N.quotientResidue (j (G.map s v))
    have h : G.map (r • s) v = baseStalkScalar structureMap (point i) r • G.map s v :=
      stalk_map_smul_apply structureMap (point i) r s v
    rw [h]
    change N.quotientResidue (j.hom (baseStalkScalar structureMap (point i) r • G.map s v)) = _
    rw [map_smul]
    change N.quotientResidue (Ideal.Quotient.mk _ (baseStalkScalar structureMap (point i) r) *
      j (G.map s v)) = _
    rw [map_mul]
    change N.residue (baseStalkScalar structureMap (point i) r) * _ = _
    rw [N.residueOnBase]

/-- Stalks jointly detect a zero morphism of scheme modules. -/
theorem hom_eq_zero_of_stalk_zero {P Q : X.Modules} (s : P ⟶ Q)
    (hs : ∀ p : X, (stalkFunctor X p).map s = 0) : s = 0 := by
  ext U v
  change s.app U v = 0
  let Q' : TopCat.Sheaf Ab X.carrier := ⟨Q.presheaf, Q.isSheaf⟩
  refine TopCat.Presheaf.section_ext Q' U _ _ ?_
  intro p hp
  have hg := AlgebraicGeometry.SheafOfModules.stalkMap_germ X.ringCatSheaf p
    (M := P) (N := Q) s U hp v
  have hz := congrArg (fun f => f (P.presheaf.germ U p hp v)) (hs p)
  change (AlgebraicGeometry.SheafOfModules.stalkMap X.ringCatSheaf p s).hom
    ((P.presheaf.germ U p hp).hom v) = 0 at hz
  exact hg.symm.trans (hz.trans (map_zero _).symm)

omit [Mono a] [Mono b] in
/-- Where either branch inclusion is invertible, the quotient by their
sum has zero stalk. -/
theorem node_stalk_isZero_of_branch_iso (p : X)
    (h : IsIso ((stalkFunctor X p).map a) ∨ IsIso ((stalkFunctor X p).map b)) :
    IsZero ((stalkFunctor X p).obj (node a b)) := by
  let G := stalkFunctor X p
  let π := cokernel.π (biprod.desc a b)
  let : Epi (G.map π) := G.map_epi π
  have ha : a ≫ π = 0 := by
    calc
      _ = (biprod.inl ≫ biprod.desc a b) ≫ π := by rw [biprod.inl_desc]
      _ = 0 := by rw [Category.assoc, cokernel.condition, comp_zero]
  have hb : b ≫ π = 0 := by
    calc
      _ = (biprod.inr ≫ biprod.desc a b) ≫ π := by rw [biprod.inr_desc]
      _ = 0 := by rw [Category.assoc, cokernel.condition, comp_zero]
  have hz : G.map π = 0 := by
    rcases h with ha' | hb'
    · let : IsIso (G.map a) := ha'
      apply (cancel_epi (G.map a)).mp
      rw [← G.map_comp, ha, G.map_zero, comp_zero]
    · let : IsIso (G.map b) := hb'
      apply (cancel_epi (G.map b)).mp
      rw [← G.map_comp, hb, G.map_zero, comp_zero]
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_epi (G.map π)).mp
  rw [Category.comp_id, comp_zero, hz]

/-- If the node quotient is supported on the chosen rational points,
the section evaluations detect every nonzero section. -/
theorem nodeSectionEvaluation_injective
    {ι : Type v} (point : ι → X) (frames : ∀ i, FramedNode structureMap a b (point i))
    (eP : ∀ i, (stalkFunctor X (point i)).obj P ≅
      ModuleCat.of (X.presheaf.stalk (point i)) (X.presheaf.stalk (point i)))
    (hoff : ∀ p : X, (¬ ∃ i, point i = p) →
      IsIso ((stalkFunctor X p).map a) ∨ IsIso ((stalkFunctor X p).map b)) :
    Function.Injective (nodeSectionEvaluation point frames eP) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro s hs
  apply hom_eq_zero_of_stalk_zero
  intro p
  by_cases hp : ∃ i, point i = p
  · obtain ⟨i, rfl⟩ := hp
    let N := frames i
    let G := stalkFunctor X (point i)
    let e := eP i
    let j := N.comparison.rightIso
    have hi := congrFun hs i
    change N.quotientResidue (j.hom (G.map s (e.inv (1 : X.presheaf.stalk (point i))))) = 0 at hi
    have hj : j.hom (G.map s (e.inv (1 : X.presheaf.stalk (point i)))) = 0 :=
      N.quotientResidue_injective (hi.trans (map_zero _).symm)
    have hv : G.map s (e.inv (1 : X.presheaf.stalk (point i))) = 0 :=
      (ConcreteCategory.bijective_of_isIso j.hom).injective (hj.trans (map_zero _).symm)
    apply (cancel_epi e.inv).mp
    rw [comp_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    let d := e.inv ≫ G.map s
    have he := d.hom.map_smul r (1 : X.presheaf.stalk (point i))
    change d (r * 1) = r • d (1 : X.presheaf.stalk (point i)) at he
    change d r = 0
    have hd : d (1 : X.presheaf.stalk (point i)) = 0 := hv
    rwa [mul_one, hd, smul_zero] at he
  · exact (node_stalk_isZero_of_branch_iso p (hoff p hp)).eq_of_tgt _ _

/-- Finitely many such rational nodes bound the dimension of sections of
the node module by their number. -/
theorem finrank_nodeSections_le
    {ι : Type v} [Fintype ι] (point : ι → X) (frames : ∀ i, FramedNode structureMap a b (point i))
    (eP : ∀ i, (stalkFunctor X (point i)).obj P ≅
      ModuleCat.of (X.presheaf.stalk (point i)) (X.presheaf.stalk (point i)))
    (hoff : ∀ p : X, (¬ ∃ i, point i = p) →
      IsIso ((stalkFunctor X p).map a) ∨ IsIso ((stalkFunctor X p).map b)) :
    letI := baseLinear structureMap
    Module.finrank k (P ⟶ node a b) ≤ Fintype.card ι := by
  let := baseLinear structureMap
  change Module.finrank k (P ⟶ node a b) ≤ Fintype.card ι
  calc
    _ ≤ Module.finrank k (ι → k) := LinearMap.finrank_le_finrank_of_injective
      (nodeSectionEvaluation_injective point frames eP hoff)
    _ = _ := by simp

def schemeUnit (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- The unit sheaf has its canonical rank-one frame on every stalk. -/
def unitStalkFrame (X : Scheme.{u}) (p : X) :
    (stalkFunctor X p).obj (schemeUnit X) ≅
      ModuleCat.of (X.presheaf.stalk p) (X.presheaf.stalk p) :=
  let e := stalkRingComparison X p
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).functor.mapIso
      (AlgebraicGeometry.stalkUnitLinearEquiv X.ringCatSheaf p).toModuleIso ≪≫
    ModuleCat.restrictScalarsIsoOfEquiv e

/-- In the usual Hom-from-the-unit representation of global sections,
the dimension of the global sections of the node sheaf is at most the
number of chosen rational nodes. -/
theorem finrank_nodeGlobalSections_le
    {ι : Type v} [Fintype ι] (point : ι → X) (frames : ∀ i, FramedNode structureMap a b (point i))
    (hoff : ∀ p : X, (¬ ∃ i, point i = p) →
      IsIso ((stalkFunctor X p).map a) ∨ IsIso ((stalkFunctor X p).map b)) :
    letI := baseLinear structureMap
    Module.finrank k (schemeUnit X ⟶ node a b) ≤ Fintype.card ι :=
  finrank_nodeSections_le point frames (fun i => unitStalkFrame X (point i)) hoff

/-- Read the usual top sections as a vector space over the base field. -/
abbrev topSectionsModule (structureMap : X ⟶ Spec (.of k)) (P : X.Modules) :
    Module k Γ(P, ⊤) :=
  Module.compHom _ ((Scheme.ΓSpecIso (.of k)).inv ≫ structureMap.appTop).hom

/-- Identify morphisms from the unit with ordinary global sections, using
the same scalar action as the evaluation maps. -/
def unitHomEquivTopLinear (structureMap : X ⟶ Spec (.of k)) (P : X.Modules) :
    letI := baseLinear structureMap
    letI := topSectionsModule structureMap P
    (schemeUnit X ⟶ P) ≃ₗ[k] Γ(P, ⊤) := by
  let := baseLinear structureMap
  let := topSectionsModule structureMap P
  change (schemeUnit X ⟶ P) ≃ₗ[k] Γ(P, ⊤)
  let e : (schemeUnit X ⟶ P) ≃ Γ(P, ⊤) :=
    (SheafOfModules.unitHomEquiv P).trans
      (Stacks.SheafOfModules.FiniteTypeKernel.sectionsEquivOfTerminal P
        (isTerminalTop (α := X.Opens)))
  refine { __ := e, map_add' := fun _ _ => rfl, map_smul' := ?_ }
  intro r t
  let φ := ((Scheme.ΓSpecIso (.of k)).inv ≫ structureMap.appTop).hom
  change (r • t).val.app (op ⊤) (1 : X.ringCatSheaf.obj.obj (op ⊤)) =
    φ r • t.val.app (op ⊤) (1 : X.ringCatSheaf.obj.obj (op ⊤))
  exact Scheme.smul_val_app_top X k φ r t (1 : X.ringCatSheaf.obj.obj (op ⊤))

/-- The dimension bound in ordinary global sections notation. -/
theorem finrank_nodeTopSections_le
    {ι : Type v} [Fintype ι] (point : ι → X) (frames : ∀ i, FramedNode structureMap a b (point i))
    (hoff : ∀ p : X, (¬ ∃ i, point i = p) →
      IsIso ((stalkFunctor X p).map a) ∨ IsIso ((stalkFunctor X p).map b)) :
    letI := topSectionsModule structureMap (node a b)
    Module.finrank k Γ(node a b, ⊤) ≤ Fintype.card ι := by
  let := baseLinear structureMap
  let := topSectionsModule structureMap (node a b)
  change Module.finrank k Γ(node a b, ⊤) ≤ Fintype.card ι
  rw [← (unitHomEquivTopLinear structureMap (node a b)).finrank_eq]
  exact finrank_nodeGlobalSections_le point frames hoff

end HartshorneC.BranchSheaf

module

public import HartshorneC.DivisorSheafStalk
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.BaseRingLinear

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite

namespace HartshorneC.BranchSheaf

universe u w

variable {k : Type u} [Field k] {X : Scheme.{u}} (structureMap : X ⟶ Spec (.of k))

/-- The linear structure given by the structure morphism. The spelling of
the scalar map agrees with the one in `Scheme.linearOver`. -/
abbrev baseLinear : Linear k X.Modules :=
  Scheme.linearOfRingHom.{u, u} X k ((Scheme.ΓSpecIso (.of k)).inv ≫ structureMap.appTop).hom

/-- Map a base scalar into the local ring of the scheme. -/
def baseStalkScalar (p : X) : k →+* X.presheaf.stalk p :=
  (X.presheaf.germ ⊤ p trivial).hom.comp
    ((Scheme.ΓSpecIso (.of k)).inv ≫ structureMap.appTop).hom

/-- Scalar multiplication on a stalk is multiplication by the germ of the
base scalar. -/
theorem stalk_map_smul_apply {T P : X.Modules} (p : X) (r : k) (t : T ⟶ P)
    (v : (stalkFunctor X p).obj T) :
    letI := baseLinear structureMap
    (stalkFunctor X p).map (r • t) v =
      baseStalkScalar structureMap p r • (stalkFunctor X p).map t v := by
  let := baseLinear structureMap
  let G := AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf p
  let e := stalkRingComparison X p
  let v' : G.obj T := v
  change G.map (r • t) v' = e (baseStalkScalar structureMap p r) • G.map t v'
  obtain ⟨U, hU, s, hv⟩ := T.presheaf.exists_germ_eq v'
  rw [← hv]
  let φ := ((Scheme.ΓSpecIso (.of k)).inv ≫ structureMap.appTop).hom
  let b := X.presheaf.map (homOfLE (le_top (a := U))).op (φ r)
  have hg := AlgebraicGeometry.SheafOfModules.stalkMap_germ X.ringCatSheaf p
    (M := T) (N := P) (r • t) U hU s
  have hgt := AlgebraicGeometry.SheafOfModules.stalkMap_germ X.ringCatSheaf p
    (M := T) (N := P) t U hU s
  have hl := Stacks.SheafOfModules.smul_val_app X.ringCatSheaf k ⊤ isTerminalTop φ
    (M := T) (N := P) r t (op U) s
  change (r • t).val.app (op U) s = b • t.val.app (op U) s at hl
  have hs := PresheafOfModules.germ_ringCat_smul P.val p U hU b (t.val.app (op U) s)
  have hr : (TopCat.Presheaf.germ (C := RingCat.{u}) X.ringCatSheaf.obj U p hU)
      b = e (baseStalkScalar structureMap p r) := by
    have he := Stacks.PullbackTensorIso.stalkRingEquiv_germ X.toRingedSpace p U hU b
    refine he.symm.trans (congrArg e ?_)
    change (X.presheaf.germ U p hU) b = (X.presheaf.germ ⊤ p trivial) (φ r)
    exact TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE le_top) p hU _
  refine hg.trans ((congrArg (P.presheaf.germ U p hU) hl).trans (hs.trans ?_))
  let z' : G.obj P := P.presheaf.germ U p hU (t.val.app (op U) s)
  exact (congrArg (fun c : (TopCat.Presheaf.stalk (C := RingCat.{u}) X.ringCatSheaf.obj p) =>
    c • z') hr).trans
      (congrArg (fun z : G.obj P => e (baseStalkScalar structureMap p r) • z) hgt.symm)

/-- A framed rational node over the base field. The residue map identifies
the quotient by the two branch equations with the base field. -/
structure FramedNode {A B M : X.Modules} (a : A ⟶ M) (b : B ⟶ M) (p : X) where
  x : X.presheaf.stalk p
  y : X.presheaf.stalk p
  frameA : (stalkFunctor X p).obj A ≅ ModuleCat.of (X.presheaf.stalk p) (X.presheaf.stalk p)
  frameB : (stalkFunctor X p).obj B ≅ ModuleCat.of (X.presheaf.stalk p) (X.presheaf.stalk p)
  frameM : (stalkFunctor X p).obj M ≅ ModuleCat.of (X.presheaf.stalk p) (X.presheaf.stalk p)
  mapA : (stalkFunctor X p).map a ≫ frameM.hom = frameA.hom ≫ koszulCoefficient x
  mapB : (stalkFunctor X p).map b ≫ frameM.hom = frameB.hom ≫ koszulCoefficient y
  regX : IsLeftRegular x
  regXY : IsLeftRegular (x * y)
  regPair : ∀ r : X.presheaf.stalk p, x ∣ y * r → x ∣ r
  residue : X.presheaf.stalk p →+* k
  residueOnBase : ∀ r : k, residue (baseStalkScalar structureMap p r) = r
  residueKernel : RingHom.ker residue = Ideal.span ({x, y} : Set (X.presheaf.stalk p))

variable {structureMap} {A B M W : X.Modules} {a : A ⟶ M} {b : B ⟶ M}
variable [Mono a] [Mono b] {p : X} (N : FramedNode structureMap a b p)

/-- Local trivializations induce the comparison with the branch sequence. -/
abbrev FramedNode.comparison :=
  localComparison (stalkFunctor X p) a b N.frameA N.frameB N.frameM N.x N.y
    N.mapA N.mapB N.regXY N.regPair

/-- The value of the pushout coefficient after reducing at this node. -/
def FramedNode.pushoutValue (t : pullback a b ⟶ W)
    (q : (stalkFunctor X p).obj W ⟶ ModuleCat.of (X.presheaf.stalk p) (X.presheaf.stalk p)) : k :=
  N.residue (coefficientInFrame N.comparison.leftIso ((stalkFunctor X p).map t) q)

/-- Evaluate a coefficient morphism in the chosen frames at all the
rational nodes. -/
def pushoutEvaluation
    {ι : Type*} (point : ι → X) (frames : ∀ i, FramedNode structureMap a b (point i))
    (q : ∀ i, (stalkFunctor X (point i)).obj W ⟶
      ModuleCat.of (X.presheaf.stalk (point i)) (X.presheaf.stalk (point i))) :
    letI := baseLinear structureMap
    (pullback a b ⟶ W) →ₗ[k] (ι → k) := by
  let := baseLinear structureMap
  change (pullback a b ⟶ W) →ₗ[k] (ι → k)
  refine
    { toFun := fun t i => (frames i).pushoutValue t (q i)
      map_add' := ?_
      map_smul' := ?_ }
  · intro s t
    funext i
    let N := frames i
    let G := stalkFunctor X (point i)
    let v : G.obj (pullback a b) := N.comparison.leftIso.inv (1 : X.presheaf.stalk (point i))
    change N.residue (q i (G.map (s + t) v)) =
      N.residue (q i (G.map s v)) + N.residue (q i (G.map t v))
    rw [Functor.map_add]
    change N.residue ((q i).hom (G.map s v + G.map t v)) = _
    rw [map_add, map_add]
  · intro r t
    funext i
    let N := frames i
    let G := stalkFunctor X (point i)
    let v : G.obj (pullback a b) := N.comparison.leftIso.inv (1 : X.presheaf.stalk (point i))
    change N.residue (q i (G.map (r • t) v)) = r * N.residue (q i (G.map t v))
    have h : G.map (r • t) v = baseStalkScalar structureMap (point i) r • G.map t v :=
      stalk_map_smul_apply structureMap (point i) r t v
    rw [h]
    change N.residue ((q i).hom (baseStalkScalar structureMap (point i) r • G.map t v)) = _
    rw [map_smul, smul_eq_mul, map_mul, N.residueOnBase]

/-- A nonzero value at one of the chosen rational nodes detects the
global pushout of the branch class. -/
theorem pushout_ne_zero_of_evaluation_ne_zero [HasExt.{w} X.Modules]
    {ι : Type*} (point : ι → X) (frames : ∀ i, FramedNode structureMap a b (point i))
    (q : ∀ i, (stalkFunctor X (point i)).obj W ⟶
      ModuleCat.of (X.presheaf.stalk (point i)) (X.presheaf.stalk (point i)))
    (t : pullback a b ⟶ W)
    (ht : pushoutEvaluation point frames q t ≠ 0) :
    (schemeExtension a b).yoneda.comp (Ext.mk₀ t) (add_zero 2) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, (frames i).pushoutValue t (q i) ≠ 0 := by
    by_contra! hz
    exact ht (funext hz)
  let N := frames i
  apply extension_yoneda_comp_ne_zero_of_stalk_value a b (point i)
    N.frameA N.frameB N.frameM N.x N.y N.mapA N.mapB N.regX N.regXY N.regPair t (q i)
  dsimp only
  intro hzero
  apply hi
  apply RingHom.mem_ker.mp
  rw [N.residueKernel]
  exact Ideal.Quotient.eq_zero_iff_mem.mp hzero

end HartshorneC.BranchSheaf

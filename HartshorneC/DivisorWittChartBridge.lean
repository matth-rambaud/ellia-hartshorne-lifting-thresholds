module

public import HartshorneC.DivisorWittEulerChart
public import StacksFrontier.AlgebraicGeometry.PullbackSections.Qcqs
public import StacksFrontier.AlgebraicGeometry.ReflexiveHull.StructureSheaf

/-! The coordinate projections evaluated on differentials of the affine
chart ratios, after pullback to an arbitrary open of the curve. -/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjEulerSequence Stacks.AlgebraicGeometry.ProjPolyChart
open Stacks.AlgebraicGeometry.ProjTrivialization Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry.SectionsBaseChange Stacks.ConormalSequenceRight

namespace HartshorneC.WittCurve

universe u

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] twistMinusOneFamily

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem evalAt_dualMap {X : Scheme.{u}} {F G : X.Modules} {U : X.Opens}
    (m : F ⟶ G) (s : Γ(dualSheaf G, U)) (x : Γ(F, U)) :
    evalAt F ((dualMap m).app U s) x = evalAt G s (m.app U x) := rfl

variable {X Y : Scheme.{u}} (i : X ⟶ Y)
  {V : Y.Opens} {U : X.Opens} (h : U ≤ i ⁻¹ᵁ V)

/-- The pullback of a section to a specified open, as an additive map. -/
abbrev localPullback (F : Y.Modules) := pullbackSectionsHom i F V U h

theorem localPullback_smul (F : Y.Modules) (a : Γ(Y, V)) (b : Γ(F, V)) :
    localPullback i h F (a • b) = (i.appLE V U h).hom a • localPullback i h F b := by
  simp only [localPullback, pullbackSectionsHom, AddMonoidHom.comp_apply,
    pullbackUnitSections_smul]
  exact ((Scheme.Modules.pullback i).obj F).val.map_smul (homOfLE h).op _ _

theorem localPullback_naturality {F G : Y.Modules} (m : F ⟶ G) (a : Γ(F, V)) :
    ((Scheme.Modules.pullback i).map m).app U (localPullback i h F a) =
      localPullback i h G (m.app V a) :=
  Scheme.Modules.pullbackSection_naturality i m V U h a

theorem localPullback_unit (a : Γ(Y, V)) :
    (Scheme.Modules.pullbackUnitIso i).hom.app U
      (localPullback i h (unitModule Y) a) = (i.appLE V U h).hom a := by
  change (Scheme.Modules.pullbackUnitIso i).hom.app U
    (((Scheme.Modules.pullback i).obj (unitModule Y)).presheaf.map (homOfLE h).op
      (pullbackUnitSections i (unitModule Y) V a)) = _
  refine ((Scheme.Modules.pullbackUnitIso i).hom.app_presheaf_map
    (homOfLE h) (pullbackUnitSections i (unitModule Y) V a)).trans ?_
  have hu := Scheme.Modules.pullbackUnitIso_homEquiv i
  rw [Adjunction.homEquiv_unit] at hu
  have hb : (Scheme.Modules.pullbackUnitIso i).hom.app (i ⁻¹ᵁ V)
      (pullbackUnitSections i (unitModule Y) V a) = (i.app V).hom a :=
    congrArg (fun t : Y.unitModule ⟶
      (Scheme.Modules.pushforward i).obj X.unitModule => Scheme.Modules.Hom.app t V a) hu
  exact congrArg (restrictFunction h) hb

variable {R : Type u} [CommRing R] {C : Scheme.{u}} (j : C ⟶ wittProjectiveSpace R)
  (i₀ : Fin 4)

abbrev wittCoordinateOpen (R : Type u) [CommRing R] (i₀ : Fin 4) :
    (wittProjectiveSpace R).Opens :=
  ProjectiveSpectrum.basicOpen (polyGrading R 3) (MvPolynomial.X i₀)

local notation "V₀" => wittCoordinateOpen R i₀

variable {W : C.Opens}

/-- The ratio of the two indicated homogeneous coordinates on an open of
the source mapping into the denominator chart. -/
abbrev pullbackRatio (hw : W ≤ j ⁻¹ᵁ V₀) (k : Fin 4) : Γ(C, W) :=
  (j.appLE V₀ W hw).hom (chartFracSection R 3 i₀ k)

/-- Pull back the inverse-coordinate trivialization from the chart. -/
def pullbackInvCoordinate (hw : W ≤ j ⁻¹ᵁ V₀) : Γ(inverseCoordinateLine j, W) :=
  localPullback j hw (twistMinusOneFamily R 3 i₀) (invCoordSection R 3 i₀ (le_refl V₀))

/-- The pullback of the differential of an ambient coordinate ratio. -/
def pullbackRatioDifferential (hw : W ≤ j ⁻¹ᵁ V₀) (k : Fin 4) :
    Γ((Scheme.Modules.pullback j).obj (eulerCotangent R), W) :=
  localPullback j hw (eulerCotangent R)
    ((Scheme.Hom.universalRelativeDerivation (wittProjectiveStructure R)).d
      (chartFracSection R 3 i₀ k))

/-- The functional generating the dual of the pulled back unit module. -/
def pulledUnitFunctional (U : C.Opens) :
    Γ(dualSheaf ((Scheme.Modules.pullback j).obj (eulerQuotient R)), U) :=
  (dualMap (Scheme.Modules.pullbackUnitIso j).hom).app U (unitFunctional C U)

/-- The four distinguished global sections of the coordinate line. -/
def coordinateSection (k : Fin 4) : Γ(coordinateLine j, ⊤) :=
  (coordinateScale j k).app ⊤ (pulledUnitFunctional j ⊤)

theorem pulledUnitFunctional_restrict {U U' : C.Opens} (hh : U' ≤ U) :
    restrictSection hh (pulledUnitFunctional j U) = pulledUnitFunctional j U' := by
  unfold pulledUnitFunctional
  refine ((dualMap (Scheme.Modules.pullbackUnitIso j).hom).app_presheaf_map
    (homOfLE hh) _).symm.trans ?_
  exact congrArg ((dualMap (Scheme.Modules.pullbackUnitIso j).hom).app U')
    (map_unitFunctional C (homOfLE hh))

theorem coordinateSection_restrict (k : Fin 4) :
    restrictSection (le_top : W ≤ ⊤) (coordinateSection j k) =
      (coordinateScale j k).app W (pulledUnitFunctional j W) := by
  unfold coordinateSection
  refine ((coordinateScale j k).app_presheaf_map
    (homOfLE (le_top : W ≤ ⊤)) _).symm.trans ?_
  exact congrArg ((coordinateScale j k).app W) (pulledUnitFunctional_restrict j le_top)

theorem evalAt_coordinateSection (hw : W ≤ j ⁻¹ᵁ V₀) (k : Fin 4) :
    evalAt (inverseCoordinateLine j) (restrictSection (le_top : W ≤ ⊤)
      (coordinateSection j k)) (pullbackInvCoordinate j i₀ hw) =
      pullbackRatio j i₀ hw k := by
  rw [coordinateSection_restrict]
  unfold coordinateScale pulledUnitFunctional pullbackInvCoordinate
  erw [evalAt_dualMap, evalAt_dualMap, localPullback_naturality]
  change (Scheme.Modules.pullbackUnitIso j).hom.app W
    (localPullback j hw (eulerQuotient R)
      ((coordinateContraction R k).val.app (op V₀) (invCoordSection R 3 i₀ le_rfl))) = _
  refine Eq.trans (congrArg (fun x => (Scheme.Modules.pullbackUnitIso j).hom.app W
    (localPullback j hw (eulerQuotient R) x)) (contraction_invCoord_eq_chart_ratio R 3 i₀ k)) ?_
  exact localPullback_unit j hw _

theorem evalAt_coordinateTangentProjection (hw : W ≤ j ⁻¹ᵁ V₀) (k l : Fin 4) (s : Γ(coordinateLine j, W)) :
    evalAt ((Scheme.Modules.pullback j).obj (eulerCotangent R))
      ((coordinateTangentProjection j l).app W s) (pullbackRatioDifferential j i₀ hw k) =
      ((if l = k then 1 else 0) - (if l = i₀ then pullbackRatio j i₀ hw k else 0)) *
        evalAt (inverseCoordinateLine j) s (pullbackInvCoordinate j i₀ hw) := by
  classical
  rw [coordinateTangentProjection, tangentFromCoordinates]
  change evalAt _ ((dualMap ((Scheme.Modules.pullback j).map (eulerInc R))).app W
    ((dualMap ((Scheme.Modules.pullback j).map (eulerProj R l))).app W s)) _ = _
  erw [evalAt_dualMap, evalAt_dualMap, pullbackRatioDifferential,
    localPullback_naturality, localPullback_naturality]
  have he := eulerFirstArrow_chart_ratio R 3 i₀ k l
  change (eulerProj R l).app V₀ ((eulerInc R).app V₀
    ((Scheme.Hom.universalRelativeDerivation (wittProjectiveStructure R)).d
      (chartFracSection R 3 i₀ k))) = _ at he
  erw [he, map_sub]
  have hm : localPullback j hw (twistMinusOneFamily R 3 l) (chartRatioInverseFrame R 3 i₀ k) =
      pullbackRatio j i₀ hw k • pullbackInvCoordinate j i₀ hw :=
    localPullback_smul j hw (twistMinusOneFamily R 3 l) (chartFracSection R 3 i₀ k)
      (invCoordSection R 3 i₀ le_rfl)
  have hs : localPullback j hw (twistMinusOneFamily R 3 l)
        (if l = k then invCoordSection R 3 i₀ le_rfl else 0) -
      localPullback j hw (twistMinusOneFamily R 3 l)
        (if l = i₀ then chartRatioInverseFrame R 3 i₀ k else 0) =
      ((if l = k then 1 else 0) - (if l = i₀ then pullbackRatio j i₀ hw k else 0)) •
        pullbackInvCoordinate j i₀ hw := by
    split_ifs <;> simp only [map_zero, hm, sub_smul, one_smul,
      zero_smul, pullbackInvCoordinate] <;> rfl
  erw [hs]
  exact evalAt_smul_right _ _ _ _

variable [IsImmersion j] [Smooth (j ≫ wittProjectiveStructure R)]

theorem conormal_app_pullbackRatioDifferential (hw : W ≤ j ⁻¹ᵁ V₀) (k : Fin 4) :
    (conormalShortComplex j (wittProjectiveStructure R)).g.app W
      (pullbackRatioDifferential j i₀ hw k) =
        (Scheme.Hom.universalRelativeDerivation (j ≫ wittProjectiveStructure R)).d
          (pullbackRatio j i₀ hw k) := by
  let p := wittProjectiveStructure R
  let r := chartFracSection R 3 i₀ k
  let g := (conormalShortComplex j p).g
  change g.app W (pullbackRatioDifferential j i₀ hw k) = _
  have e := Scheme.Hom.relativeDifferentialsMap_app_d
    (f := j) (p := p) (p' := j ≫ p) (𝟙 _) (by simp) V₀ r
  rw [Adjunction.homEquiv_unit] at e
  have er := congrArg (fun x => restrictSection hw x) e
  have hres := g.app_presheaf_map (homOfLE hw) (pullbackUnitSections j (eulerCotangent R) V₀
    ((Scheme.Hom.universalRelativeDerivation p).d r))
  exact hres.trans (er.trans
    ((Scheme.Hom.universalRelativeDerivation (j ≫ p)).d_map (homOfLE hw).op _).symm)

theorem evalAt_tangent_inclusion (hw : W ≤ j ⁻¹ᵁ V₀) (k : Fin 4)
    (s : Γ((normalSequence j (wittProjectiveStructure R)).X₁, W)) :
    evalAt ((Scheme.Modules.pullback j).obj (eulerCotangent R))
      ((normalSequence j (wittProjectiveStructure R)).f.app W s)
      (pullbackRatioDifferential j i₀ hw k) =
      evalAt (Scheme.Hom.relativeDifferentials (j ≫ wittProjectiveStructure R)) s
        ((Scheme.Hom.universalRelativeDerivation (j ≫ wittProjectiveStructure R)).d
          (pullbackRatio j i₀ hw k)) := by
  change evalAt _ ((dualMap (conormalShortComplex j (wittProjectiveStructure R)).g).app W s)
    _ = _
  rw [evalAt_dualMap]
  exact congrArg (evalAt _ s) (conormal_app_pullbackRatioDifferential j i₀ hw k)

#print axioms pullbackRatio
#print axioms pullbackInvCoordinate
#print axioms pullbackRatioDifferential
#print axioms evalAt_coordinateTangentProjection
#print axioms evalAt_coordinateSection
#print axioms evalAt_tangent_inclusion

end HartshorneC.WittCurve

module

public import HartshorneC.OddSplitTransfer
public import StacksFrontier.AlgebraicGeometry.Thickenings.ConormalSheafSquareComposition
public import StacksFrontier.AlgebraicGeometry.Conormal.IsoSquare
public import StacksFrontier.Topology.Sheaves.Functors.Module.PullbackCompSupplement

/-!
# Naturality of conormal reduction

A morphism of lifted ambient schemes and its reduction induce a
commutative comparison square on the conormal modules of the two
special subschemes.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open RingedSpaceModuleAdjunction Stacks.Divisors

namespace HartshorneC.OddSplit

universe u

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-- The pullback map on conormal modules on the closed subschemes. -/
def closedConormalSquareMap {C X E Y : Scheme.{u}} (i : C ⟶ X) (j : E ⟶ Y)
    [IsClosedImmersion i] [IsClosedImmersion j]
    (e : C ⟶ E) (p : X ⟶ Y) (h : i ≫ p = e ≫ j) :
    (Scheme.Modules.pullback e).obj (closedConormal j) ⟶ closedConormal i :=
  Stacks.ClosedImmersion.conormalSheafMap
    (i := i.toLRSHom.toShHom) (j := j.toLRSHom.toShHom)
    (f := e.toLRSHom.toShHom) (k := p.toLRSHom.toShHom)
    (Stacks.Immersion.toShHom_square h)

private theorem closedConormalSquareMap_id_eq_intrinsic
    {X₀ X : Scheme.{u}} (r : X₀ ⟶ X) [IsClosedImmersion r] (D : X₀.IdealSheafData) :
    (Scheme.Modules.pullbackId D.subscheme).inv.app _ ≫
      closedConormalSquareMap D.subschemeι (D.subschemeι ≫ r) (𝟙 _) r
        (Category.id_comp _).symm = intrinsicConormalReduction r D := by
  let i := D.subschemeι
  let j := i ≫ r
  let e : D.subscheme ⟶ D.subscheme := 𝟙 _
  let c : i ≫ r = e ≫ j := (Category.id_comp _).symm
  let N := closedConormal i
  let M := closedConormal j
  let p := closedConormalSquareMap i j e r c
  let adj := Scheme.Modules.pullbackPushforwardAdjunction e
  have hunit : adj.unit.app M = (Scheme.Modules.pullbackId D.subscheme).inv.app M := by
    have hu := unit_conjugateEquiv Adjunction.id adj
      (Scheme.Modules.pullbackId D.subscheme).hom M
    rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at hu
    change 𝟙 _ = adj.unit.app M ≫ (Scheme.Modules.pullbackId D.subscheme).hom.app M at hu
    apply (cancel_mono ((Scheme.Modules.pullbackId D.subscheme).hom.app M)).1
    rw [← hu]
    exact ((Scheme.Modules.pullbackId D.subscheme).app M).inv_hom_id.symm
  have hp : adj.homEquiv M N p = (Scheme.Modules.pullbackId D.subscheme).inv.app M ≫ p := by
    rw [Adjunction.homEquiv_unit]
    change adj.unit.app M ≫ p = _
    rw [hunit]
  let F := Scheme.Modules.pushforward j
  apply (Stacks.ClosedImmersion.fullyFaithfulPushforward j).map_injective
  change F.map ((Scheme.Modules.pullbackId D.subscheme).inv.app M ≫ p) =
    F.map (intrinsicConormalReduction r D)
  rw [pushforward_intrinsicConormalReduction]
  change F.map ((Scheme.Modules.pullbackId D.subscheme).inv.app M ≫ p) =
    F.map (adj.homEquiv M N p) ≫
      ((modulePushforwardSquareIso e.toLRSHom.toShHom r.toLRSHom.toShHom
        i.toLRSHom.toShHom j.toLRSHom.toShHom (Stacks.Immersion.toShHom_square c)).inv.app N) ≫
      (specialConormalPushforwardIso r D).hom
  rw [hp]
  rfl

private theorem conormalSheafMap_congr
    {C E X Y : RingedSpace.{u, u}} {i : C ⟶ X} {j : E ⟶ Y}
    {e e' : C ⟶ E} {p p' : X ⟶ Y}
    (he : e = e') (hp : p = p')
    (h : i ≫ p = e ≫ j) (h' : i ≫ p' = e' ≫ j)
    (ht : (modulePullback e).obj (Stacks.ClosedImmersion.conormalSheaf j) =
      (modulePullback e').obj (Stacks.ClosedImmersion.conormalSheaf j)) :
    Stacks.ClosedImmersion.conormalSheafMap h =
      eqToHom ht ≫ Stacks.ClosedImmersion.conormalSheafMap h' := by
  subst e' p'
  simp

private theorem modulePullbackComp_id_left_hom_app
    {C E : RingedSpace.{u, u}} (e : C ⟶ E)
    (M : SheafOfModules.{u} (structureSheafRing E)) :
    (modulePullbackComp (𝟙 C) e).hom.app M =
      (modulePullbackId C).inv.app ((modulePullback e).obj M) :=
  congrArg (fun iso => iso.inv.app M)
    (SheafOfModules.pullback_comp_id (φ := structureSheafHom e))

open Stacks.ClosedImmersion in
private theorem conormalSheafMap_reduction_naturality
    {C E X₀ X Y₀ Y : RingedSpace.{u, u}} (i : C ⟶ X₀) (j : E ⟶ Y₀)
    (r : X₀ ⟶ X) (b : Y₀ ⟶ Y) (e : C ⟶ E) (p₀ : X₀ ⟶ Y₀) (p : X ⟶ Y)
    (h₀ : i ≫ p₀ = e ≫ j) (h : r ≫ p = p₀ ≫ b)
    (hl : (i ≫ r) ≫ p = e ≫ (j ≫ b)) :
    conormalSheafMap hl ≫ (modulePullbackId C).inv.app (conormalSheaf (i ≫ r)) ≫
        conormalSheafMap (i := i) (j := i ≫ r) (f := 𝟙 C) (k := r)
          (Category.id_comp (i ≫ r)).symm =
      (modulePullback e).map ((modulePullbackId E).inv.app (conormalSheaf (j ≫ b)) ≫
        conormalSheafMap (i := j) (j := j ≫ b) (f := 𝟙 E) (k := b)
          (Category.id_comp (j ≫ b)).symm) ≫ conormalSheafMap h₀ := by
  let M := conormalSheaf (j ≫ b)
  have he : 𝟙 C ≫ e = e ≫ 𝟙 E := (Category.id_comp _).trans (Category.comp_id _).symm
  have c₁ : i ≫ r ≫ p = (𝟙 C ≫ e) ≫ (j ≫ b) := by
    simpa only [Category.assoc, Category.id_comp] using hl
  have c₂ : i ≫ p₀ ≫ b = (e ≫ 𝟙 E) ≫ (j ≫ b) := by
    rw [← h, ← Category.assoc, hl, Category.comp_id]
  have hc := conormalSheafMap_congr he h c₁ c₂
    (rfl : (modulePullback (𝟙 C ≫ e)).obj M = (modulePullback (e ≫ 𝟙 E)).obj M)
  rw [conormalSheafMap_comp (i₀ := i) (i₁ := i ≫ r) (i₂ := j ≫ b)
    (f₁ := 𝟙 C) (k₁ := r) (f₂ := e) (k₂ := p) (Category.id_comp _).symm hl c₁,
    conormalSheafMap_comp (i₀ := i) (i₁ := j) (i₂ := j ≫ b)
      (f₁ := e) (k₁ := p₀) (f₂ := 𝟙 E) (k₂ := b) h₀ (Category.id_comp _).symm c₂] at hc
  simpa only [eqToHom_refl, Category.id_comp, modulePullbackComp_id_left_hom_app,
    modulePullbackComp_id_right_hom_app, ← (modulePullbackId C).inv.naturality_assoc,
    Functor.id_map, Functor.map_comp, Category.assoc] using hc

/-- The two comparison maps induced by a lifted morphism commute with
conormal reduction on the closed subschemes. -/
theorem closedConormalSquareMap_reduction_naturality
    {X₀ X Y₀ Y : Scheme.{u}} (r : X₀ ⟶ X) (b : Y₀ ⟶ Y)
    [IsClosedImmersion r] [IsClosedImmersion b]
    (D : X₀.IdealSheafData) (E : Y₀.IdealSheafData)
    (e : D.subscheme ⟶ E.subscheme) (p₀ : X₀ ⟶ Y₀) (p : X ⟶ Y)
    (h₀ : D.subschemeι ≫ p₀ = e ≫ E.subschemeι) (h : r ≫ p = p₀ ≫ b)
    (hl : (D.subschemeι ≫ r) ≫ p = e ≫ (E.subschemeι ≫ b)) :
    closedConormalSquareMap (D.subschemeι ≫ r) (E.subschemeι ≫ b) e p hl ≫
        intrinsicConormalReduction r D =
      (Scheme.Modules.pullback e).map (intrinsicConormalReduction b E) ≫
        closedConormalSquareMap D.subschemeι E.subschemeι e p₀ h₀ := by
  rw [← closedConormalSquareMap_id_eq_intrinsic r D,
    ← closedConormalSquareMap_id_eq_intrinsic b E]
  exact conormalSheafMap_reduction_naturality
    D.subschemeι.toLRSHom.toShHom E.subschemeι.toLRSHom.toShHom
    r.toLRSHom.toShHom b.toLRSHom.toShHom e.toLRSHom.toShHom p₀.toLRSHom.toShHom
    p.toLRSHom.toShHom (Stacks.Immersion.toShHom_square h₀)
    (congrArg (fun a : X₀ ⟶ Y => a.toLRSHom.toShHom) h)
    (Stacks.Immersion.toShHom_square hl)

/-- An ambient section and a section of the special conormal comparison
give a section of conormal reduction on the source divisor. -/
theorem exists_intrinsicConormalReduction_section_of_ambient_morphism
    {X₀ X Y₀ Y : Scheme.{u}} (r : X₀ ⟶ X) (b : Y₀ ⟶ Y)
    [IsClosedImmersion r] [IsClosedImmersion b]
    (D : X₀.IdealSheafData) (E : Y₀.IdealSheafData)
    (e : D.subscheme ⟶ E.subscheme) (p₀ : X₀ ⟶ Y₀) (p : X ⟶ Y)
    (h₀ : D.subschemeι ≫ p₀ = e ≫ E.subschemeι) (h : r ≫ p = p₀ ≫ b)
    (s : closedConormal E.subschemeι ⟶ closedConormal (E.subschemeι ≫ b))
    (hs : s ≫ intrinsicConormalReduction b E = 𝟙 _)
    (s₀ : closedConormal D.subschemeι ⟶
      (Scheme.Modules.pullback e).obj (closedConormal E.subschemeι))
    (hs₀ : s₀ ≫ closedConormalSquareMap D.subschemeι E.subschemeι e p₀ h₀ = 𝟙 _) :
    ∃ σ : closedConormal D.subschemeι ⟶ closedConormal (D.subschemeι ≫ r),
      σ ≫ intrinsicConormalReduction r D = 𝟙 _ := by
  have hl : (D.subschemeι ≫ r) ≫ p = e ≫ (E.subschemeι ≫ b) := by
    rw [Category.assoc, h, ← Category.assoc, h₀, Category.assoc]
  let F := Scheme.Modules.pullback e
  let a := closedConormalSquareMap (D.subschemeι ≫ r) (E.subschemeι ≫ b) e p hl
  refine ⟨s₀ ≫ F.map s ≫ a, ?_⟩
  rw [Category.assoc, Category.assoc, closedConormalSquareMap_reduction_naturality
    r b D E e p₀ p h₀ h hl, ← Category.assoc (F.map s), ← F.map_comp, hs, F.map_id,
    Category.id_comp, hs₀]

open Stacks.ClosedImmersion in
private theorem conormalSheafMap_comp_of_id
    {C E X Y Z : RingedSpace.{u, u}} (i : C ⟶ X) (j : C ⟶ Y) (k : E ⟶ Z)
    (e : C ⟶ E) (p : X ⟶ Y) (q : Y ⟶ Z)
    (h₁ : i ≫ p = 𝟙 C ≫ j) (h₂ : j ≫ q = e ≫ k)
    (h₃ : i ≫ p ≫ q = e ≫ k) :
    conormalSheafMap h₃ =
      conormalSheafMap h₂ ≫ (modulePullbackId C).inv.app (conormalSheaf j) ≫
        conormalSheafMap h₁ := by
  let M := conormalSheaf k
  have hc : i ≫ p ≫ q = (𝟙 C ≫ e) ≫ k := h₃.trans
    (congrArg (fun d => d ≫ k) (Category.id_comp e)).symm
  have hw := conormalSheafMap_congr (Category.id_comp e) (rfl : p ≫ q = p ≫ q) hc h₃
    (rfl : (modulePullback (𝟙 C ≫ e)).obj M = (modulePullback e).obj M)
  have hw' : conormalSheafMap h₃ = conormalSheafMap hc := by
    simpa only [eqToHom_refl, Category.id_comp] using hw.symm
  refine hw'.trans ?_
  simpa only [modulePullbackComp_id_left_hom_app,
    ← (modulePullbackId C).inv.naturality_assoc, Functor.id_map] using
    conormalSheafMap_comp h₁ h₂ hc

open Stacks.ClosedImmersion in
/-- Isomorphisms of a pair of schemes induce isomorphisms of conormal modules. -/
theorem isIso_closedConormalSquareMap {C X E Y : Scheme.{u}} (i : C ⟶ X) (j : E ⟶ Y)
    [IsClosedImmersion i] [IsClosedImmersion j]
    (e : C ⟶ E) (p : X ⟶ Y) [IsIso e] [IsIso p] (h : i ≫ p = e ≫ j) :
    IsIso (closedConormalSquareMap i j e p h) := by
  let iR := i.toLRSHom.toShHom
  let jR := j.toLRSHom.toShHom
  let eR : C.toRingedSpace ≅ E.toRingedSpace := ⟨e.toLRSHom.toShHom,
    (inv e).toLRSHom.toShHom, congrArg (fun m => m.toLRSHom.toShHom) (IsIso.hom_inv_id e),
    congrArg (fun m => m.toLRSHom.toShHom) (IsIso.inv_hom_id e)⟩
  let pR : X.toRingedSpace ≅ Y.toRingedSpace := ⟨p.toLRSHom.toShHom,
    (inv p).toLRSHom.toShHom, congrArg (fun m => m.toLRSHom.toShHom) (IsIso.hom_inv_id p),
    congrArg (fun m => m.toLRSHom.toShHom) (IsIso.inv_hom_id p)⟩
  have c : iR ≫ pR.hom = eR.hom ≫ jR := Stacks.Immersion.toShHom_square h
  let a := idealSheafIsoOfSquare eR pR iR jR c
  have ha : idealSheafMap c = a.inv := by
    apply (cancel_mono (idealSheafι iR)).1
    rw [idealSheafMap_comp_ι, ← idealSheafIsoOfSquare_hom_comp_pullback_ι eR pR iR jR c]
    exact (a.inv_hom_id_assoc _).symm
  have : IsIso (idealSheafMap c) := by
    rw [ha]
    infer_instance
  change IsIso ((pullbackCompIso c _).hom ≫ (modulePullback iR).map (idealSheafMap c))
  infer_instance

/-- A split conormal comparison remains split when the target closed
immersion is presented by its defining ideal sheaf. -/
theorem exists_section_closedConormalSquareMap_toImage
    {C X Y : Scheme.{u}} (i : C ⟶ X) (j : C ⟶ Y)
    [IsClosedImmersion i] [IsClosedImmersion j]
    (p : X ⟶ Y) (h : i ≫ p = j)
    (s : closedConormal i ⟶ closedConormal j)
    (hs : s ≫ ((Scheme.Modules.pullbackId C).inv.app _ ≫
      closedConormalSquareMap i j (𝟙 C) p (h.trans (Category.id_comp _).symm)) = 𝟙 _) :
    ∃ s₀ : closedConormal i ⟶
      (Scheme.Modules.pullback j.toImage).obj (closedConormal j.ker.subschemeι),
      s₀ ≫ closedConormalSquareMap i j.ker.subschemeι j.toImage p
        (h.trans j.toImage_imageι.symm) = 𝟙 _ := by
  let k := j.ker.subschemeι
  let e := j.toImage
  have h₁ : i ≫ p = 𝟙 C ≫ j := h.trans (Category.id_comp _).symm
  have h₂ : j ≫ 𝟙 Y = e ≫ k := (Category.comp_id _).trans j.toImage_imageι.symm
  have h₃ : i ≫ p ≫ 𝟙 Y = e ≫ k := by
    rw [Category.comp_id, h]
    exact j.toImage_imageι.symm
  have hw := conormalSheafMap_comp_of_id
    i.toLRSHom.toShHom j.toLRSHom.toShHom k.toLRSHom.toShHom e.toLRSHom.toShHom
    p.toLRSHom.toShHom (𝟙 Y : Y ⟶ Y).toLRSHom.toShHom
    (Stacks.Immersion.toShHom_square h₁) (Stacks.Immersion.toShHom_square h₂)
    (Stacks.Immersion.toShHom_square h₃)
  have heq : closedConormalSquareMap i k e p (h.trans j.toImage_imageι.symm) =
      closedConormalSquareMap j k e (𝟙 Y) h₂ ≫ (Scheme.Modules.pullbackId C).inv.app _ ≫
        closedConormalSquareMap i j (𝟙 C) p h₁ := by
    exact hw
  have : IsIso e := inferInstanceAs (IsIso j.toImage)
  have : IsIso (closedConormalSquareMap j k e (𝟙 Y) h₂) :=
    isIso_closedConormalSquareMap j k e (𝟙 Y) h₂
  refine ⟨s ≫ inv (closedConormalSquareMap j k e (𝟙 Y) h₂), ?_⟩
  rw [Category.assoc, heq, IsIso.inv_hom_id_assoc, hs]

#print axioms closedConormalSquareMap_reduction_naturality
#print axioms exists_intrinsicConormalReduction_section_of_ambient_morphism
#print axioms exists_section_closedConormalSquareMap_toImage

end HartshorneC.OddSplit

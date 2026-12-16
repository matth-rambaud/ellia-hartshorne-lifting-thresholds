module

public import HartshorneC.OddSplitConormal
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.NaiveCotangentBaseChangeConormalCompatibility
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.EtaleSectionsComparison

/-!
# Splitting the special conormal comparison by lifting the equation differential
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Hom
open Stacks.ConormalSequenceRight
open Stacks.Immersion

namespace HartshorneC.OddSplit

universe u

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {C X Y S : Scheme.{u}} (i : C ⟶ X) (j : C ⟶ Y)
  (f : X ⟶ Y) (comm : i ≫ f = j) (p : Y ⟶ S)

include comm in
private theorem comm_identity : i ≫ f = 𝟙 C ≫ j :=
  Eq.trans comm (Category.id_comp j).symm

/-- The pullback of the differential of the ambient morphism to the common
closed subscheme. -/
def specialDifferentialsMap :
    (Scheme.Modules.pullback j).obj (relativeDifferentials p) ⟶
      (Scheme.Modules.pullback i).obj (relativeDifferentials (f ≫ p)) :=
  (Scheme.Modules.pullbackCongr comm.symm).hom.app _ ≫
    (Scheme.Modules.pullbackComp i f).inv.app _ ≫
      (Scheme.Modules.pullback i).map
        (relativeDifferentialsMap f p (f ≫ p) (𝟙 S) (by simp))

private theorem differentialMap_comp_eqToHom {Z W S : Scheme.{u}} (k : Z ⟶ W) (p : W ⟶ S)
    {q q' : Z ⟶ S} (e : q = q') (h : k ≫ p = q ≫ 𝟙 S) (h' : k ≫ p = q' ≫ 𝟙 S) :
    relativeDifferentialsMap k p q (𝟙 S) h ≫
        eqToHom (congrArg relativeDifferentials e) =
      relativeDifferentialsMap k p q' (𝟙 S) h' := by
  subst q'
  simp

/-- The two maps from the pulled-back ambient differentials to the
differentials on the closed subscheme agree. -/
theorem specialDifferentialsMap_comp :
    specialDifferentialsMap i j f comm p ≫
        relativeDifferentialsMap i (f ≫ p) (i ≫ (f ≫ p)) (𝟙 S) (by simp) =
      relativeDifferentialsMap j p (j ≫ p) (𝟙 S) (by simp) ≫
        eqToHom (congrArg relativeDifferentials
          ((congrArg (fun k : C ⟶ Y => k ≫ p) comm.symm).trans (Category.assoc i f p))) := by
  subst j
  let e : (i ≫ f) ≫ p = i ≫ (f ≫ p) := Category.assoc i f p
  let α := (Scheme.Modules.pullbackComp i f).inv.app (relativeDifferentials p)
  let d := (Scheme.Modules.pullback i).map
    (relativeDifferentialsMap f p (f ≫ p) (𝟙 S) (by simp))
  let g := relativeDifferentialsMap i (f ≫ p) ((i ≫ f) ≫ p) (𝟙 S) (by simp)
  let g' := relativeDifferentialsMap i (f ≫ p) (i ≫ (f ≫ p)) (𝟙 S) (by simp)
  let g₀ := relativeDifferentialsMap (i ≫ f) p ((i ≫ f) ≫ p) (𝟙 S) (by simp)
  let t := eqToHom (congrArg relativeDifferentials e)
  change (𝟙 _ ≫ α ≫ d) ≫ g' = g₀ ≫ t
  have ht : g ≫ t = g' := differentialMap_comp_eqToHom i (f ≫ p) e _ _
  have hcomp : d ≫ g = (Scheme.Modules.pullbackComp i f).hom.app _ ≫ g₀ :=
    relativeDifferentialsMap_comp_pullbackComp p i f
  rw [Category.id_comp, ← ht, Category.assoc,
    ← Category.assoc d, hcomp]
  simp [α]

variable [IsClosedImmersion i] [IsClosedImmersion j]

/-- Comparison from the ideal-sheaf pullback to the source of the
conormal sequence. -/
def closedConormalSequenceIso (q : X ⟶ S) :
    closedConormal i ≅ (conormalShortComplex i q).X₁ :=
  conormalSheafSelfIso i ≪≫ (Stacks.Conormal.DefiningIdealBridge.conormalSheafBridge i).symm

/-- The conormal differential of a closed immersion, expressed on its
intrinsic conormal module. -/
def closedConormalDifferential (q : X ⟶ S) :
    closedConormal i ⟶ (Scheme.Modules.pullback i).obj (relativeDifferentials q) :=
  (closedConormalSequenceIso i q).hom ≫ conormalDifferential i q

/-- The intrinsic conormal differential sends the class of a local equation to
the pullback of its differential. -/
theorem closedConormalDifferential_app_equation (q : X ⟶ S) (U : X.affineOpens)
    (x : i.ker.ideal U) :
    (closedConormalDifferential i q).val.app (op (i ⁻¹ᵁ U.val))
      ((closedConormalQuotient i).val.app (op U.val) (idealSection i.ker U x)) =
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (relativeDifferentials q)).val.app
      (op U.val) ((universalRelativeDerivation q).d (x : Γ(X, U.val))) := by
  let e := (Scheme.IdealSheafData.kerUnitSubmoduleIsoIdealSheaf i).hom
  let y := e.val.app (op U.val) (idealSection i.ker U x)
  have hy : Stacks.Conormal.idealSection i U.val y = (x : Γ(X, U.val)) := by
    exact congrArg (fun m => m.val.app (op U.val) (idealSection i.ker U x))
      (Scheme.IdealSheafData.kerUnitSubmoduleIsoIdealSheaf_hom_comp_idealSheafι i)
  have hd := conormalDifferential_canonicalConormalQuotientMap i q U.val y
  exact hd.trans (congrArg
    (fun z : Γ(X, U.val) =>
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
        (relativeDifferentials q)).val.app (op U.val) ((universalRelativeDerivation q).d z)) hy)

/-- The conormal morphism of the special square before applying the
pullback unitor. -/
def specialConormalPullbackMap :
    (Scheme.Modules.pullback (𝟙 C)).obj (closedConormal j) ⟶ closedConormal i :=
  Stacks.ClosedImmersion.conormalSheafMap
    (i := i.toLRSHom.toShHom) (j := j.toLRSHom.toShHom)
    (f := (𝟙 C : C ⟶ C).toLRSHom.toShHom) (k := f.toLRSHom.toShHom)
    (toShHom_square (show i ≫ f = 𝟙 C ≫ j by rw [comm, Category.id_comp]))

/-- The comparison of the two intrinsic conormals, normalized by the pullback unitor. -/
def specialConormalComparison : closedConormal j ⟶ closedConormal i :=
  (Scheme.Modules.pullbackId C).inv.app (closedConormal j) ≫ specialConormalPullbackMap i j f comm

private theorem specialDifferentialsMap_identity :
    (Scheme.Modules.pullbackId C).inv.app _ ≫
        pullbackSquareDifferentialsMap j i (𝟙 C) f (comm_identity i j f comm) p
          (f ≫ p) (𝟙 S) (by simp) =
      specialDifferentialsMap i j f comm p := by
  unfold pullbackSquareDifferentialsMap specialDifferentialsMap
  have h {a b c : C ⟶ Y} (e : a = b) (e' : b = c) (M : Y.Modules) :
      (Scheme.Modules.pullbackCongr e).hom.app M ≫
          (Scheme.Modules.pullbackCongr e').hom.app M =
        (Scheme.Modules.pullbackCongr (e.trans e')).hom.app M := by
    subst b
    subst c
    simp [Scheme.Modules.pullbackCongr]
  let M := relativeDifferentials p
  let G := (Scheme.Modules.pullbackCongr (Category.id_comp j)).hom.app M
  let G' := (Scheme.Modules.pullbackCongr (Category.id_comp j).symm).hom.app M
  let E := (Scheme.Modules.pullbackId C).inv.app ((Scheme.Modules.pullback j).obj M)
  let P := (Scheme.Modules.pullbackComp (𝟙 C) j).hom.app M
  have hG : G' ≫ G = 𝟙 _ := by
    exact (h (Category.id_comp j).symm (Category.id_comp j) M).trans
      (show (Scheme.Modules.pullbackCongr (Eq.refl j)).hom.app M = 𝟙 _ from rfl)
  have hP : (Scheme.Modules.pullbackComp (𝟙 C) j).inv.app M ≫
      (Scheme.Modules.pullbackId C).hom.app ((Scheme.Modules.pullback j).obj M) = G := by
    have hu := NatTrans.congr_app (Scheme.Modules.pseudofunctor_right_unitality j) M
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
      CategoryTheory.eqToHom_app] at hu
    simpa [G, Scheme.Modules.pullbackCongr] using hu
  have hE : E ≫ P = G' := (cancel_mono G).mp (by
    rw [hG, Category.assoc, ← hP, ← Category.assoc P]
    dsimp only [P, E]
    rw [Iso.hom_inv_id_app, Category.id_comp, Iso.inv_hom_id_app] <;> rfl)
  rw [← Category.assoc, hE, ← Category.assoc, h]

/-- The conormal differential commutes with the special comparison. -/
theorem specialConormalComparison_comp_closedConormalDifferential :
    specialConormalComparison i j f comm ≫ closedConormalDifferential i (f ≫ p) =
      closedConormalDifferential j p ≫ specialDifferentialsMap i j f comm p := by
  let F := Scheme.Modules.pullback (𝟙 C)
  let c := specialConormalPullbackMap i j f comm
  let e := Scheme.Modules.pullbackId C
  let a := (conormalSheafSelfIso j).hom
  let b := (Stacks.Conormal.DefiningIdealBridge.conormalSheafBridge j).inv ≫
    conormalDifferential j p
  let D := pullbackSquareDifferentialsMap j i (𝟙 C) f (comm_identity i j f comm) p
    (f ≫ p) (𝟙 S) (by simp)
  have hn := immersionConormalSheafMap_comp_conormalDifferential j i (𝟙 C) f
    (comm_identity i j f comm) p (f ≫ p) (𝟙 S) (by simp)
  change F.map (conormalSheafSelfIso j).inv ≫ c ≫ (conormalSheafSelfIso i).hom ≫
      (Stacks.Conormal.DefiningIdealBridge.conormalSheafBridge i).inv ≫
        conormalDifferential i (f ≫ p) = F.map b ≫ D at hn
  change e.inv.app _ ≫ c ≫ (conormalSheafSelfIso i).hom ≫
      (Stacks.Conormal.DefiningIdealBridge.conormalSheafBridge i).inv ≫
        conormalDifferential i (f ≫ p) = (a ≫ b) ≫ specialDifferentialsMap i j f comm p
  have hcancel : F.map a ≫ F.map (conormalSheafSelfIso j).inv = 𝟙 _ := by
    rw [← F.map_comp]
    simp [a]
  rw [← specialDifferentialsMap_identity i j f comm p]
  calc
    _ = e.inv.app _ ≫ F.map a ≫ (F.map (conormalSheafSelfIso j).inv ≫
        c ≫ (conormalSheafSelfIso i).hom ≫
          (Stacks.Conormal.DefiningIdealBridge.conormalSheafBridge i).inv ≫
            conormalDifferential i (f ≫ p)) := by
      rw [← Category.assoc (F.map a), hcancel, Category.id_comp]
      rfl
    _ = (a ≫ b) ≫ e.inv.app _ ≫ D := by
      rw [hn, ← Category.assoc (F.map a), ← F.map_comp, ← Category.assoc,
        show e.inv.app _ ≫ F.map (a ≫ b) = (a ≫ b) ≫ e.inv.app _ from
          (e.inv.naturality (a ≫ b)).symm, Category.assoc]

/-- If the equation differential lifts to the target's differentials along
the divisor, the special conormal comparison has a section. The morphism
β is the restriction of the twisted differential section, read as a
map from the Cartier conormal line. -/
theorem exists_section_specialConormalComparison_of_differential
    (hC : Smooth (i ≫ (f ≫ p)))
    (β : closedConormal i ⟶ (Scheme.Modules.pullback j).obj (relativeDifferentials p))
    (hβ : β ≫ specialDifferentialsMap i j f comm p = closedConormalDifferential i (f ≫ p)) :
    ∃ σ : closedConormal i ⟶ closedConormal j,
      σ ≫ specialConormalComparison i j f comm = 𝟙 _ := by
  let A := conormalShortComplex i (f ≫ p)
  let B := conormalShortComplex j p
  have hC' : Smooth (j ≫ p) := by
    rw [← comm, Category.assoc]
    exact hC
  have hA := conormalShortComplex_shortExact i (f ≫ p) hC
  have hB := conormalShortComplex_shortExact j p hC'
  let : Mono A.f := hA.mono_f
  let : Mono B.f := hB.mono_f
  have hβg : β ≫ B.g = 0 := by
    let e := eqToHom (congrArg relativeDifferentials
      ((congrArg (fun k : C ⟶ Y => k ≫ p) comm.symm).trans (Category.assoc i f p)))
    have he : B.g ≫ e = specialDifferentialsMap i j f comm p ≫ A.g :=
      (specialDifferentialsMap_comp i j f comm p).symm
    apply (cancel_mono e).mp
    calc
      (β ≫ B.g) ≫ e = (β ≫ specialDifferentialsMap i j f comm p) ≫ A.g := by
        rw [Category.assoc, he, Category.assoc]
      _ = 0 ≫ e := by
        rw [hβ, zero_comp]
        change ((closedConormalSequenceIso i (f ≫ p)).hom ≫ A.f) ≫ A.g = 0
        rw [Category.assoc, A.zero, comp_zero]
  obtain ⟨σ', hσ'⟩ := hB.exact.lift' β hβg
  let eB : closedConormal j ≅ B.X₁ := closedConormalSequenceIso j p
  let σ := σ' ≫ eB.inv
  have hσ : σ ≫ closedConormalDifferential j p = β := by
    change (σ' ≫ eB.inv) ≫ eB.hom ≫ B.f = β
    rw [Category.assoc, Iso.inv_hom_id_assoc, hσ']
  have : Mono (closedConormalDifferential i (f ≫ p)) := by
    change Mono ((closedConormalSequenceIso i (f ≫ p)).hom ≫ A.f)
    infer_instance
  refine ⟨σ, (cancel_mono (closedConormalDifferential i (f ≫ p))).mp ?_⟩
  rw [Category.assoc, specialConormalComparison_comp_closedConormalDifferential,
    ← Category.assoc, hσ, hβ, Category.id_comp]

#print axioms exists_section_specialConormalComparison_of_differential

end HartshorneC.OddSplit

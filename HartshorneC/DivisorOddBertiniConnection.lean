module

public import HartshorneC.DivisorOddBertiniHorizontal
public import HartshorneC.PinchOddEquationCartier
public import HartshorneC.FullPrimeCurveDifferentialCoordinates
public import StacksFrontier.RingTheory.TensorProduct.OneTmulKernel
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.ClosedFibreGenericPoint
public import StacksFrontier.AlgebraicGeometry.Flatness.FlatteningFunctors.FlatPullbackStalk
public import StacksFrontier.Topology.Sober.Generization

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom CategoryTheory Opposite TopologicalSpace
open Stacks.SheafOfModules Stacks.SheafOfModules.TensorGenerator
open Stacks.SheafOfModules.TensorStalkRingedSpace
open scoped TensorProduct

namespace HartshorneC

universe u

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {X S : Scheme.{u}} (f : X ⟶ S)

private abbrev hRing := (structureSheafRing X.toRingedSpace).property

/-- In a line-bundle frame, tensoring a differential with the generator
identifies relative differential forms with the target of the connection. -/
theorem connectionTmul_frame_bijective {L : X.Modules} {U : X.Opens}
    (b : GeneratorSections X.toRingedSpace L U) :
    Function.Bijective (connectionTmul f L (op U) b.val) := by
  let Ω := relativeDifferentials f
  let e := overIsoOfGenerator L b
  let iso := tensorSheafBraiding X.presheaf (hRing (X := X)) Ω L
  let c := ((SheafOfModules.forget X.ringCatSheaf ⋙
    PresheafOfModules.evaluation _ (op U)).mapIso iso).toLinearEquiv
  let t := tensorSectionsEquiv X.presheaf (hRing (X := X)) U Ω L e
  have he : generator X.presheaf (hRing (X := X)) U L e = b.val :=
    overIsoSection_overIsoOfGenerator L b
  have h (a : Ω.val.obj (op U)) : connectionTmul f L (op U) b.val a = c (t a) := by
    change connectionTmul f L (op U) b.val a = iso.hom.val.app (op U) (t a)
    unfold t
    rw [tensorSectionsEquiv_apply, he, tensorSheafBraiding_tensorSectionsAt]
    exact tensorSheafificationUnit_app_eq_tensorSectionsAt
      ⟨X.presheaf, X.toRingedSpace.IsSheaf⟩ (op U) L Ω b.val a
  rw [show connectionTmul f L (op U) b.val = c ∘ t from funext h]
  exact c.bijective.comp t.bijective

/-- The connection form in a local generator, and the Leibniz formula for
the connection on a section in that frame. -/
theorem exists_connectionForm_of_generator {L : X.Modules} {U : X.Opens}
    (nabla : ModuleConnection f L) (b : GeneratorSections X.toRingedSpace L U) :
    ∃ ω : (relativeDifferentials f).val.obj (op U),
      ∀ a : Γ(X,U), nabla.d (op U) (a • b.val) =
        connectionTmul f L (op U) b.val
          ((universalRelativeDerivation f).d a + a • ω) := by
  obtain ⟨ω,hω⟩ := (connectionTmul_frame_bijective f b).surjective (nabla.d (op U) b.val)
  refine ⟨ω, fun a => ?_⟩
  rw [nabla.leibniz, ← hω]
  rw [connectionTmul_add_right, connectionTmul_smul_right]
  exact add_comm _ _

open HartshorneC.OddHorizontalJet HartshorneC.PrimeCurveLocalJet
open Stacks.RelativeDifferentialStalkMap

/-- The residue of a local relative differential in the cotangent space used
by the horizontal stalk-jet predicate. -/
noncomputable def residueLocalDifferential (U : X.Opens) (x : X) (hx : x ∈ U)
    (ω : (relativeDifferentials f).val.obj (op U)) : StalkResidueDifferentials f x := by
  classical
  let : Algebra (S.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  exact (1 : IsLocalRing.ResidueField (X.presheaf.stalk x)) ⊗ₜ[X.presheaf.stalk x]
    relativeDifferentialsStalkKaehlerEquiv f x
      ((f.relativeDifferentials.presheaf.germ U x hx).hom ω)

/-- The connection form corrected by the derivative of the local
coefficient has zero residue exactly for horizontal stalk jets. -/
theorem residueLocalDifferential_connectionForm_eq_zero
    (U : X.Opens) (x : X) (hx : x ∈ U)
    (ω : (relativeDifferentials f).val.obj (op U)) (a : Γ(X,U))
    (ha : IsHorizontalStalkJet f x 1 (residueLocalDifferential f U x hx ω)
      ((X.presheaf.germ U x hx).hom a)) :
    residueLocalDifferential f U x hx ((universalRelativeDerivation f).d a + a • ω) = 0 := by
  classical
  let R := S.presheaf.stalk (f x)
  let A := X.presheaf.stalk x
  let : Algebra R A := (f.stalkMap x).hom.toAlgebra
  let E : (relativeDifferentials f).presheaf.stalk x ≃ₗ[A] Ω[A⁄R] :=
    relativeDifferentialsStalkKaehlerEquiv f x
  let g := (X.presheaf.germ U x hx).hom a
  change IsHorizontal R A 1 (residueLocalDifferential f U x hx ω) g at ha
  have hd : E ((f.relativeDifferentials.presheaf.germ U x hx).hom
      ((universalRelativeDerivation f).d a)) = KaehlerDifferential.D R A g :=
    relativeDifferentialsStalkKaehlerEquiv_germ_d f x
      (OrderDual.toDual (⟨U, hx⟩ : OpenNhds x)) a
  have he : residueLocalDifferential f U x hx ((universalRelativeDerivation f).d a + a • ω) =
      differential R A g + IsLocalRing.residue A g • residueLocalDifferential f U x hx ω := by
    unfold residueLocalDifferential
    rw [map_add, map_add, TensorProduct.tmul_add, differential_apply]
    change (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      E ((f.relativeDifferentials.presheaf.germ U x hx).hom ((universalRelativeDerivation f).d a))
      + (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        E ((f.relativeDifferentials.presheaf.germ U x hx).hom (a • ω)) = _
    rw [hd, Stacks.ModuleStalk.germ_smul, map_smul]
    congr 1
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul']
    rfl
  rw [he, ha.1]
  exact ha.2

open Stacks.Divisors Stacks.ModuleStalk
open Stacks.Ample
open scoped Stacks.ModuleStalk Stacks.FinGenFromCover

/-- A relative differential with zero residue pulls back to zero in the
stalk of any closed subscheme whose local ring is the residue field. -/
theorem pullbackStalk_localDifferential_eq_zero_of_residue_zero
    {Z : Scheme.{u}} (j : Z ⟶ X) [IsClosedImmersion j]
    (z : Z)
    (hk : RingHom.ker (j.stalkMap z).hom =
      IsLocalRing.maximalIdeal (X.presheaf.stalk (j z)))
    (U : X.Opens) (hz : j z ∈ U) (ω : (relativeDifferentials f).val.obj (op U))
    (hω : residueLocalDifferential f U (j z) hz ω = 0) :
    pullbackStalk j (relativeDifferentials f) z
      (((relativeDifferentials f).presheaf.germ U (j z) hz).hom ω) = 0 := by
  classical
  let R := X.presheaf.stalk (j z)
  let A := Z.presheaf.stalk z
  let : Algebra (S.presheaf.stalk (f (j z))) R := (f.stalkMap (j z)).hom.toAlgebra
  let : Algebra R A := (j.stalkMap z).hom.toAlgebra
  let M := (relativeDifferentials f).presheaf.stalk (j z)
  let S₀ := S.presheaf.stalk (f (j z))
  let E : M ≃ₗ[R] Ω[R⁄S₀] := relativeDifferentialsStalkKaehlerEquiv f (j z)
  let w : M := ((relativeDifferentials f).presheaf.germ U (j z) hz).hom ω
  let m := IsLocalRing.maximalIdeal R
  change (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] E w = 0 at hω
  have hmem := (TensorProduct.one_tmul_eq_zero_iff_of_surjective_ringHom
    (IsLocalRing.residue R) IsLocalRing.residue_surjective (E w)).mp hω
  rw [IsLocalRing.ker_residue] at hmem
  have hw : w ∈ m • (⊤ : Submodule R M) := by
    have hm : Submodule.map E.symm.toLinearMap (m • ⊤) = m • (⊤ : Submodule R M) := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
    rw [← hm]
    exact ⟨E w,hmem,E.symm_apply_apply w⟩
  have hs : Function.Surjective (j.stalkMap z).hom := j.stalkMap_surjective z
  have hz' := (TensorProduct.one_tmul_eq_zero_iff_of_surjective_ringHom
    (j.stalkMap z).hom hs w).mpr (hk.symm ▸ hw)
  change (pullbackStalkBaseChange j (relativeDifferentials f) z).symm ((1 : A) ⊗ₜ[R] w) = 0
  rw [hz', map_zero]

/-- The locally chosen forms of an actual connection prescribe a
nowhere-zero section on the first infinitesimal neighborhood. Every
extension has zero residue of its connection differential in these
frames. -/
theorem exists_prescribed_connection_horizontal_sections
    {k : Type u} [Field k] [IsAlgClosed k]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (hI : (I.support : Set X).Finite)
    (hclosed : ∀ x ∈ I.support, IsClosed ({x} : Set X))
    (L : X.Modules) [IsInvertibleModule X L] (nabla : ModuleConnection p L) :
    let B := I ^ 2
    ∃ t : Γ((Scheme.Modules.pullback B.subschemeι).obj L, ⊤),
      (∀ y : B.subscheme, y ∈ nonvanishingLocus _ t) ∧
      ∀ s : Γ(L, ⊤), pullbackGlobalSections B.subschemeι L s = t →
        ∀ y : B.subscheme, ∃ (U : X.Opens) (hy : B.subschemeι y ∈ U)
          (e : GeneratorSections X.toRingedSpace L U)
          (ω : (relativeDifferentials p).val.obj (op U)) (a : Γ(X,U)),
          L.presheaf.map (homOfLE le_top).op s = a • e.val ∧
          nabla.d (op U) (a • e.val) = connectionTmul p L (op U) e.val
            ((universalRelativeDerivation p).d a + a • ω) ∧
          residueLocalDifferential p U (B.subschemeι y) hy
            ((universalRelativeDerivation p).d a + a • ω) = 0 := by
  let B := I ^ 2
  have he (y : B.subscheme) : ∃ U : X.Opens, B.subschemeι y ∈ U ∧
      Nonempty (GeneratorSections X.toRingedSpace L U) := by
    obtain ⟨U,hU,a,ha⟩ := exists_bijective_smul_of_isInvertible (X := X.toRingedSpace) L
      (B.subschemeι y)
    exact ⟨U,hU,⟨⟨a,ha⟩⟩⟩
  choose U hU hE using he
  let e (y : B.subscheme) := (hE y).some
  choose ω hω using fun y : B.subscheme => exists_connectionForm_of_generator p nabla (e y)
  let b (y : B.subscheme) := (L.presheaf.germ (U y) (B.subschemeι y) (hU y)).hom (e y).val
  have hb (y : B.subscheme) : IsStalkBasis L (B.subschemeι y) (b y) :=
    isStalkBasis_germ_of_bijective_smul (e y).val (e y).property _ (hU y)
  obtain ⟨t, hnv, ht⟩ := exists_sections_horizontal_on_square_finite_support p I hI hclosed
    L b hb (fun y => residueLocalDifferential p (U y) (B.subschemeι y) (hU y) (ω y))
  refine ⟨t, hnv, fun s hs y => ?_⟩
  obtain ⟨a, ha⟩ := ((e y).property (U y) le_rfl).surjective
    (L.presheaf.map (homOfLE le_top).op s)
  have heq : a • (e y).val = L.presheaf.map (homOfLE le_top).op s := by
    change a • L.val.restrictₛₗ (homOfLE (le_rfl : U y ≤ U y)).op (e y).val = _ at ha
    rw [show (homOfLE (le_rfl : U y ≤ U y)).op = 𝟙 (op (U y)) from Subsingleton.elim _ _,
      PresheafOfModules.restrictₛₗ_id_apply] at ha
    exact ha
  have hg : (X.presheaf.germ (U y) (B.subschemeι y) (hU y)).hom a • b y =
      (L.presheaf.Γgerm (B.subschemeι y)).hom s := by
    change (X.presheaf.germ (U y) (B.subschemeι y) (hU y)).hom a •
      (L.presheaf.germ (U y) (B.subschemeι y) (hU y)).hom (e y).val = _
    rw [← Stacks.ModuleStalk.germ_smul, heq,
      TopCat.Presheaf.Γgerm_res_apply L.presheaf]
  exact ⟨U y, hU y, e y, ω y, a, heq.symm, hω y a,
    residueLocalDifferential_connectionForm_eq_zero p _ _ _ _ _ (ht s hs y _ hg)⟩

open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.ClosedImmersion

/-- At the points of a reduced closed subscheme supported on closed points,
its local ring map has kernel the maximal ideal. -/
theorem ker_stalkMap_eq_maximalIdeal_of_reduced_closed_support
    (I : X.IdealSheafData) [AlgebraicGeometry.IsReduced I.subscheme]
    (hclosed : ∀ x ∈ I.support, IsClosed ({x} : Set X)) (y : I.subscheme) :
    RingHom.ker (I.subschemeι.stalkMap y).hom =
      IsLocalRing.maximalIdeal (X.presheaf.stalk (I.subschemeι y)) := by
  let j := I.subschemeι
  have hc (z : I.subscheme) : IsClosed ({z} : Set I.subscheme) := by
    have hz : j z ∈ (I.support : Set X) := by
      rw [← I.range_subschemeι]
      exact ⟨z,rfl⟩
    have he : j ⁻¹' ({j z} : Set X) = ({z} : Set I.subscheme) := by
      ext w
      exact j.isClosedEmbedding.injective.eq_iff
    rw [← he]
    exact (hclosed _ hz).preimage j.continuous
  have hgen : y ∈ genericPoints I.subscheme :=
    (TopologicalSpace.mem_genericPoints_iff_forall_specializes_eq y).2 fun z hz => by
      have hh := specializes_iff_mem_closure.mp hz
      rw [(hc z).closure_eq] at hh
      exact hh.symm
  have : _root_.IsReduced (I.subscheme.presheaf.stalk y) :=
    AlgebraicGeometry.isReduced_stalk_of_isReduced I.subscheme y
  have hr := (RingHom.ker_isRadical_iff_reduced_of_surjective (j.stalkMap_surjective y)).mpr
    (show _root_.IsReduced (I.subscheme.presheaf.stalk y) from inferInstance)
  exact hr.radical.symm.trans (Stacks.ClosedFibreGenericPoint.radical_ker_eq_maximalIdeal
    hgen (j.stalkMap y).hom)

/-- For the canonical isomorphism of a regular zero scheme, dualizing back
to its ideal is the evaluation map on the original regular section. -/
theorem dualIso_invertibleSheafIsoZeroScheme_eq {L : X.Modules}
    [IsInvertibleModule X L] (s : Γ(L, ⊤))
    (hreg : ∀ U : X.Opens, Function.Injective fun r : Γ(X,U) =>
      r • L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s)
    [IsEffectiveCartierDivisor (AlgebraicGeometry.zeroScheme X L s)] :
    let C := AlgebraicGeometry.zeroScheme X L s
    let J := idealSheafModule C
    letI := isInvertible_negativeTwist C
    letI := isIso_toDoubleDual_of_isInvertible J
    letI := isIso_zeroSchemeIdealModuleHom L s hreg
    (dualMapIso (invertibleSheafIsoZeroScheme L s hreg)).symm ≪≫
      (asIso (toDoubleDual J)).symm = asIso (zeroSchemeIdealModuleHom L s) := by
  dsimp only
  let C := AlgebraicGeometry.zeroScheme X L s
  let J := idealSheafModule C
  have : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property J :=
    isInvertible_negativeTwist C
  have := isIso_toDoubleDual_of_isInvertible J
  have := isIso_toDoubleDual_of_isInvertible L
  let q := zeroSchemeIdealModuleHom L s
  apply Iso.ext
  change dualMap (dualMap q ≫ inv (toDoubleDual L)) ≫
    inv (toDoubleDual (idealSheafModule (AlgebraicGeometry.zeroScheme X L s))) = q
  have h : dualMap (inv (toDoubleDual L)) = toDoubleDual (dualSheaf L) := by
    calc
      _ = (toDoubleDual (dualSheaf L) ≫ dualMap (toDoubleDual L)) ≫
          dualMap (inv (toDoubleDual L)) := by rw [toDoubleDual_dualMap_comp, Category.id_comp]
      _ = _ := by
        rw [Category.assoc, ← dualMap_comp, IsIso.inv_hom_id, dualMap_id, Category.comp_id]
  rw [dualMap_comp, h, ← doubleDualMap, ← toDoubleDual_naturality,
    Category.assoc, IsIso.hom_inv_id, Category.comp_id]

set_option maxHeartbeats 130000 in
/-- The pullback of a map from a line bundle vanishes if its value on
one local generator has zero pullback at each stalk. -/
theorem pullback_map_eq_zero_of_local_stalk_generators
    {Z : Scheme.{u}} (j : Z ⟶ X) {M N : X.Modules} (α : M ⟶ N)
    (h : ∀ z : Z, ∃ (U : X.Opens) (hU : j z ∈ U) (t : Γ(M,U)),
      IsStalkBasis M (j z) ((M.presheaf.germ U (j z) hU).hom t) ∧
        pullbackStalk j N z ((N.presheaf.germ U (j z) hU).hom (α.app U t)) = 0) :
    (Scheme.Modules.pullback j).map α = 0 := by
  let M' := (Scheme.Modules.pullback j).obj M
  let N' := (Scheme.Modules.pullback j).obj N
  let α' := (Scheme.Modules.pullback j).map α
  apply (AlgebraicGeometry.SheafOfModules.eq_zero_iff_stalkMap_apply_eq_zero Z.ringCatSheaf α').mpr
  intro z w
  obtain ⟨U,hU,t,ht,hα⟩ := h z
  have ht' := ht.pullbackStalk (p := j) (x := z)
  let m := pullbackStalk j M z ((M.presheaf.germ U (j z) hU).hom t)
  obtain ⟨r, hr⟩ := ht'.surjective w
  obtain ⟨r', he⟩ := Stacks.FinGenFromCover.exists_ringStalk_smul_eq M' z r m
  have hrw : w = r' • m := hr.symm.trans he
  let η := (Scheme.Modules.pullbackPushforwardAdjunction j).unit
  have hn : α ≫ η.app N = η.app M ≫ (Scheme.Modules.pushforward j).map α' :=
    η.naturality α
  have hna : (η.app N).val.app (op U) (α.app U t) =
      α'.app (j ⁻¹ᵁ U) ((η.app M).val.app (op U) t) :=
    congrArg (fun φ => φ.val.app (op U) t) hn
  have hm : m = (M'.presheaf.germ (j ⁻¹ᵁ U) z hU).hom ((η.app M).val.app (op U) t) :=
    pullbackStalk_germ j M z U hU t
  have hn' : pullbackStalk j N z ((N.presheaf.germ U (j z) hU).hom (α.app U t)) =
      (N'.presheaf.germ (j ⁻¹ᵁ U) z hU).hom ((η.app N).val.app (op U) (α.app U t)) :=
    pullbackStalk_germ j N z U hU (α.app U t)
  let F := (AlgebraicGeometry.SheafOfModules.stalkMap Z.ringCatSheaf z α').hom
  have hg : F ((M'.presheaf.germ (j ⁻¹ᵁ U) z hU).hom ((η.app M).val.app (op U) t)) =
      (N'.presheaf.germ (j ⁻¹ᵁ U) z hU).hom
        (α'.app (j ⁻¹ᵁ U) ((η.app M).val.app (op U) t)) :=
    AlgebraicGeometry.SheafOfModules.stalkMap_germ Z.ringCatSheaf z α'
      (j ⁻¹ᵁ U) hU ((η.app M).val.app (op U) t)
  have hmap : F m = 0 := calc
    F m = F ((M'.presheaf.germ (j ⁻¹ᵁ U) z hU).hom ((η.app M).val.app (op U) t)) :=
      congrArg (fun v => F v) hm
    _ = (N'.presheaf.germ (j ⁻¹ᵁ U) z hU).hom
          (α'.app (j ⁻¹ᵁ U) ((η.app M).val.app (op U) t)) := hg
    _ = (N'.presheaf.germ (j ⁻¹ᵁ U) z hU).hom ((η.app N).val.app (op U) (α.app U t)) :=
      congrArg (N'.presheaf.germ (j ⁻¹ᵁ U) z hU).hom hna.symm
    _ = pullbackStalk j N z ((N.presheaf.germ U (j z) hU).hom (α.app U t)) := hn'.symm
    _ = 0 := hα
  change F w = 0
  calc
    F w = F (r' • m) := congrArg (fun v => F v) hrw
    _ = r' • F m := F.map_smul r' m
    _ = 0 := by rw [hmap, smul_zero]

#print axioms pullback_map_eq_zero_of_local_stalk_generators
#print axioms ker_stalkMap_eq_maximalIdeal_of_reduced_closed_support
#print axioms dualIso_invertibleSheafIsoZeroScheme_eq
#print axioms exists_prescribed_connection_horizontal_sections
#print axioms pullbackStalk_localDifferential_eq_zero_of_residue_zero

#print axioms residueLocalDifferential_connectionForm_eq_zero

#print axioms exists_connectionForm_of_generator

end HartshorneC

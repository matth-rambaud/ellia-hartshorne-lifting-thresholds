module
public import HartshorneC.OddRamificationPencil
public import HartshorneC.DivisorOddBertiniConnection

/-! Local equations of the two derivative cuts. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Hom IsLocalRing
open Stacks.ModuleStalk Stacks.RelativeDifferentialStalkMap Stacks.Ample
open scoped Stacks.ModuleStalk
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {X Y : Scheme.{0}}

theorem stalk_zero_equation (L : X.Modules) [IsInvertibleModule X L] (s : Γ(L, ⊤)) (x : X)
    (t : L.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] (X.presheaf.stalk x)) :
    IdealSheafData.stalk (AlgebraicGeometry.zeroScheme X L s) x =
      Ideal.span {t ((L.presheaf.Γgerm x).hom s)} := by
  obtain ⟨U, hxU⟩ := Stacks.Divisors.exists_affineOpens_mem x
  obtain ⟨g, hxg, -, ⟨e⟩⟩ := exists_basicOpen_linearEquiv L U x hxU
  let V := X.basicOpen g
  let a := e (L.presheaf.map (homOfLE le_top).op s)
  let b := (L.presheaf.germ V x hxg).hom (e.symm 1)
  have hsmul (r : Γ(X,V)) : r • e.symm 1 = e.symm r := by
    rw [← map_smul e.symm r 1, smul_eq_mul, mul_one]
  have hs : L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s = a • e.symm 1 := by
    rw [hsmul]; exact (e.symm_apply_apply _).symm
  have hg : (L.presheaf.Γgerm x).hom s = (X.presheaf.germ V x hxg).hom a • b := by
    rw [← TopCat.Presheaf.Γgerm_res_apply (i := homOfLE (le_top : V ≤ ⊤)) L.presheaf x hxg s,
      hs, germ_smul]
  have hgen := Stacks.PicSurjectiveOpen.notMem_maximalIdeal_smul_top_germ_of_bijective_smul L
    (U.property.basicOpen g) (e.symm 1) (by rw [funext hsmul]; exact e.symm.bijective) hxg
  have hu : IsUnit (t b) := by
    by_contra hn
    apply hgen
    have hb : b = t b • t.symm 1 := by apply t.injective; simp
    rw [show (L.presheaf.germ V x hxg).hom (e.symm 1) = b from rfl, hb]
    exact Submodule.smul_mem_smul hn Submodule.mem_top
  rw [IdealSheafData.stalk_eq_map_germ _ _ ⟨V,U.property.basicOpen g⟩ hxg,
    zeroScheme_ideal_of_trivialization X L s _ e a rfl, Ideal.map_span, Set.image_singleton,
    hg, map_smul, smul_eq_mul]
  exact (Ideal.span_singleton_mul_right_unit hu _).symm

theorem maximal_le_stalk_of_reduced (I : X.IdealSheafData) [IsReduced I.subscheme]
    (hclosed : ∀ x ∈ I.support, IsClosed ({x} : Set X)) (x : X) :
    maximalIdeal (X.presheaf.stalk x) ≤ IdealSheafData.stalk I x := by
  by_cases hx : x ∈ I.support
  · obtain ⟨y,rfl⟩ := (show x ∈ Set.range I.subschemeι by rwa [I.range_subschemeι])
    rw [← IdealSheafData.ker_stalkMap_subschemeι,
      ker_stalkMap_eq_maximalIdeal_of_reduced_closed_support I hclosed]
  · rw [(IdealSheafData.stalk_eq_top_iff_not_mem_support I x).mpr hx]
    exact le_top

open TopologicalSpace

theorem maximal_le_derivative_span (g : X ⟶ Y)
    [IsInvertibleModule X (relativeDifferentials g)]
    (a b : Γ(X,⊤))
    (I : X.IdealSheafData) (hI : I = AlgebraicGeometry.zeroScheme X (relativeDifferentials g)
      ((universalRelativeDerivation g).d a) ⊔ AlgebraicGeometry.zeroScheme X
        (relativeDifferentials g) ((universalRelativeDerivation g).d b))
    [IsReduced I.subscheme] (hclosed : ∀ x ∈ I.support, IsClosed ({x} : Set X))
    (x : X) :
    let R := Y.presheaf.stalk (g x)
    let B := X.presheaf.stalk x
    letI : Algebra R B := (g.stalkMap x).hom.toAlgebra
    ∀ e : Ω[B⁄R] ≃ₗ[B] B, maximalIdeal B ≤ Ideal.span
      {e (KaehlerDifferential.D R B ((X.presheaf.Γgerm x).hom a)),
       e (KaehlerDifferential.D R B ((X.presheaf.Γgerm x).hom b))} := by
  classical
  subst I
  intro R B
  let : Algebra R B := (g.stalkMap x).hom.toAlgebra
  intro e
  let L := relativeDifferentials g
  let E : L.presheaf.stalk x ≃ₗ[B] Ω[B⁄R] := relativeDifferentialsStalkKaehlerEquiv g x
  let t : L.presheaf.stalk x ≃ₗ[B] B := E.trans e
  have he (c : Γ(X,⊤)) :
      IdealSheafData.stalk (AlgebraicGeometry.zeroScheme X L ((universalRelativeDerivation g).d c)) x =
        Ideal.span {e (KaehlerDifferential.D R B ((X.presheaf.Γgerm x).hom c))} := by
    rw [stalk_zero_equation L _ x t]
    exact congrArg (fun z => Ideal.span {e z}) (relativeDifferentialsStalkKaehlerEquiv_germ_d g x
      (OrderDual.toDual (⟨⊤, trivial⟩ : OpenNhds x)) c)
  have hs (J K : X.IdealSheafData) : IdealSheafData.stalk (J ⊔ K) x =
      IdealSheafData.stalk J x ⊔ IdealSheafData.stalk K x := by
    obtain ⟨U, hU, hx, -⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (Opens.mem_top x)
    simp only [IdealSheafData.stalk_eq_map_germ _ _ ⟨U,hU⟩ hx, Scheme.IdealSheafData.ideal_sup]
    exact Ideal.map_sup _ _ _
  have h := maximal_le_stalk_of_reduced _ hclosed x
  rw [hs, he, he, ← Ideal.span_union, Set.singleton_union] at h
  exact h

#print axioms maximal_le_derivative_span
end HartshorneC.OddSplit

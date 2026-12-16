module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import StacksFrontier.AlgebraicGeometry.AffineBaseChange.Basic
public import StacksFrontier.AlgebraicGeometry.CoherentKernel.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.FiniteType
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Functoriality
public import StacksFrontier.AlgebraicGeometry.ProperMapping.CoherenceClosure
public import StacksFrontier.AlgebraicGeometry.SchemeTheoreticSupport.Basic

/-!
# Coherence and scheme-theoretic support of the differential cokernel
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom

namespace HartshorneC.OddSplit

universe u

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

/-- The kernel and cokernel of the relative differential of a morphism between
schemes locally of finite type over a locally Noetherian base are coherent. -/
theorem differential_kernel_cokernel_isCoherent
    {X Y S : Scheme.{u}} [IsLocallyNoetherian S]
    (f : X ⟶ Y) (p : X ⟶ S) (q : Y ⟶ S) [LocallyOfFiniteType p] [LocallyOfFiniteType q]
    (hf : f ≫ q = p ≫ 𝟙 S) :
    (kernel (relativeDifferentialsMap f q p (𝟙 S) hf)).IsCoherent ∧
      (cokernel (relativeDifferentialsMap f q p (𝟙 S) hf)).IsCoherent := by
  let d := relativeDifferentialsMap f q p (𝟙 S) hf
  let E := (Scheme.Modules.pullback f).obj (relativeDifferentials q)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : E.IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback f _
  have : E.IsFiniteType :=
    AlgebraicGeometry.SheafOfModules.pullback_isFiniteType f.toLRSHom.toShHom (relativeDifferentials q)
  have hE : E.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isQuasicoherent_isFiniteType E
  have hΩ : (relativeDifferentials p).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isQuasicoherent_isFiniteType (relativeDifferentials p)
  exact ⟨Stacks.AlgebraicGeometry.ProperMapping.isCoherent_kernel hE hΩ d,
    Stacks.AlgebraicGeometry.ProperMapping.isCoherent_cokernel hE hΩ d⟩

/-- The scheme-theoretic support of a coherent module of finite support on
a proper scheme is finite over the base. -/
theorem isFinite_annihilatorSupport_of_finite_support
    {X S : Scheme.{u}} [IsLocallyNoetherian X] (p : X ⟶ S) [IsProper p]
    (N : X.Modules) [N.IsCoherent] (hN : (SheafOfModules.supp N).Finite) :
    IsFinite ((annihilatorIdeal N).subschemeι ≫ p) := by
  let J := annihilatorIdeal N
  have hJ : (Set.range J.subschemeι).Finite := by
    rw [J.range_subschemeι, ← supp_eq_support_annihilatorIdeal N]
    exact hN
  have : Finite J.subscheme :=
    (Set.finite_range_iff J.subschemeι.isEmbedding.injective).mp hJ
  let d := J.subschemeι ≫ p
  have hd : IsProper d := inferInstanceAs (IsProper (J.subschemeι ≫ p))
  refine (IsFinite.iff_isProper_and_locallyQuasiFinite d).mpr ⟨hd, ?_⟩
  exact locallyQuasiFinite_iff_finite_preimage_singleton.mpr fun _ => Set.toFinite _

/-- A morphism into a coherent module vanishes if its pullback to a closed
subscheme containing the scheme-theoretic support of the target vanishes. -/
theorem hom_eq_zero_of_pullback_subscheme_of_le_annihilator
    {X : Scheme.{u}} [IsLocallyNoetherian X] {M N : X.Modules} [N.IsCoherent]
    (a : M ⟶ N) (I : X.IdealSheafData) (hI : I ≤ annihilatorIdeal N)
    (ha : (Scheme.Modules.pullback I.subschemeι).map a = 0) : a = 0 := by
  let J := annihilatorIdeal N
  let k := Scheme.IdealSheafData.inclusion hI
  let d := J.subschemeι
  let e := Scheme.Modules.pullbackComp k I.subschemeι ≪≫
    Scheme.Modules.pullbackCongr (Scheme.IdealSheafData.inclusion_subschemeι hI)
  have hJ : (Scheme.Modules.pullback d).map a = 0 := by
    have h := e.hom.naturality a
    change (Scheme.Modules.pullback k).map ((Scheme.Modules.pullback I.subschemeι).map a) ≫
      e.hom.app N = e.hom.app M ≫ (Scheme.Modules.pullback d).map a at h
    rw [ha, Functor.map_zero, zero_comp] at h
    apply (cancel_epi (e.hom.app M)).mp
    rw [← h, comp_zero]
  obtain ⟨G, _, ⟨u⟩⟩ := exists_isCoherent_pushforward_iso_subschemeι_annihilatorIdeal N
  apply (cancel_mono u.inv).mp
  apply ((Scheme.Modules.pullbackPushforwardAdjunction d).homEquiv M G).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Functor.map_zero, zero_comp, hJ]

/-- Pullback to a closed subscheme containing the scheme-theoretic support of
the cokernel detects whether a morphism takes values in the differential image. -/
theorem comp_cokernel_π_eq_zero_of_pullback_subscheme_of_le_annihilator
    {X : Scheme.{u}} [IsLocallyNoetherian X] {A E F : X.Modules}
    (d : E ⟶ F) [(cokernel d).IsCoherent] (a : A ⟶ F)
    (I : X.IdealSheafData) (hI : I ≤ annihilatorIdeal (cokernel d))
    (ha : (Scheme.Modules.pullback I.subschemeι).map (a ≫ cokernel.π d) = 0) :
    a ≫ cokernel.π d = 0 :=
  hom_eq_zero_of_pullback_subscheme_of_le_annihilator _ I hI ha

#print axioms differential_kernel_cokernel_isCoherent
#print axioms isFinite_annihilatorSupport_of_finite_support
#print axioms comp_cokernel_π_eq_zero_of_pullback_subscheme_of_le_annihilator

end HartshorneC.OddSplit

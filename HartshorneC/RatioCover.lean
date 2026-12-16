module

public import HartshorneC.RatioLiftGenerator
public import HartshorneC.RatioFrameChange
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierSimultaneous
public import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic

/-! Simultaneous affine charts for the two special divisors and the given
invertible sheaf over a thickening of the surface. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Divisors Stacks.AlgebraicGeometry.SectionsBaseChange
open TopologicalSpace

namespace HartshorneC.Ratios

variable {S T : Scheme.{0}} {L : T.Modules} {g : S ⟶ T}
  {U V : T.Opens} {I J : S.IdealSheafData}

theorem CartierChart.regular_on (C : CartierChart I (g ⁻¹ᵁ U)) (h : V ≤ U) :
    IsLeftRegular (restrict (g.preimage_mono h) C.equation) :=
  (isRegular_iff_mem_nonZeroDivisors.mpr
    (mem_nonZeroDivisors_res C.affine C.regular.mem_nonZeroDivisors (g.preimage_mono h))).left

theorem CartierChart.span_on (C : CartierChart I (g ⁻¹ᵁ U)) (h : V ≤ U)
    (hV : IsAffineOpen (g ⁻¹ᵁ V)) :
    I.ideal ⟨g ⁻¹ᵁ V,hV⟩ = Ideal.span {restrict (g.preimage_mono h) C.equation} := by
  let f : (⟨g ⁻¹ᵁ V,hV⟩ : S.affineOpens) ≤ ⟨g ⁻¹ᵁ U,C.affine⟩ := g.preimage_mono h
  rw [← Scheme.IdealSheafData.map_ideal I f, C.span_eq, Ideal.map_span, Set.image_singleton]
  rfl

theorem simultaneous [IsClosedImmersion g] (hg : IsHomeomorph g)
    (hI : IsEffectiveCartierDivisor I) (hJ : IsEffectiveCartierDivisor J)
    (x : S) (hx : g x ∈ U) :
    ∃ V : T.Opens, IsAffineOpen V ∧ g x ∈ V ∧ V ≤ U ∧
      Nonempty (CartierChart I (g ⁻¹ᵁ V)) ∧ Nonempty (CartierChart J (g ⁻¹ᵁ V)) := by
  classical
  obtain ⟨A,hA⟩ := exists_affineOpens_mem x
  let C : Bool → S.IdealSheafData := fun b => if b then J else I
  obtain ⟨W,hxW,_,f,hf⟩ := exists_affineOpen_le_forall_ideal_eq_span Finset.univ C
    (fun b _ => by cases b <;> [exact hI;exact hJ]) A x hA
  obtain ⟨-,⟨V,hV,rfl⟩,hxV,hsub⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open
    (show g x ∈ (U : Set T) ∩ (g '' (W.val : Set S)) from ⟨hx,x,hxW,rfl⟩)
    (U.isOpen.inter (hg.isOpenMap _ W.val.isOpen))
  have hVW : g ⁻¹ᵁ V ≤ W.val := by
    intro y hy
    obtain ⟨z,hz,hzy⟩ := (hsub hy).2
    exact hg.injective hzy ▸ hz
  have aux (b : Bool) : Nonempty (CartierChart (C b) (g ⁻¹ᵁ V)) := by
    obtain ⟨hr,he⟩ := hf b (Finset.mem_univ _)
    let l : (⟨g ⁻¹ᵁ V,hV.preimage g⟩ : S.affineOpens) ≤ W := hVW
    refine ⟨⟨hV.preimage g, restrict hVW (f b), isRegular_restrict_of_le l hr, ?_⟩⟩
    rw [← Scheme.IdealSheafData.map_ideal (C b) l, he, Ideal.map_span, Set.image_singleton]
    rfl
  exact ⟨V,hV,hxV,fun _ h => (hsub h).1,aux false,aux true⟩

abbrev ratioModule (I J : S.IdealSheafData) : S.Modules := differenceTwist I J

structure Chart (I J : S.IdealSheafData) (e : (Scheme.Modules.pullback g).obj L ≅ ratioModule I J)
    (U : T.Opens) where
  affine : IsAffineOpen U
  left : CartierChart I (g ⁻¹ᵁ U)
  right : CartierChart J (g ⁻¹ᵁ U)
  s : Generator L U
  specializes : lower e U s.val = (left.difference right).val

variable {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    {π : R} {r : ℕ} {p : T ⟶ Spec (.of (Trunc π (2*r+1)))} {p₀ : S ⟶ Spec (.of K)}
    {ρ : R →+* K}

theorem chart_at [IsClosedImmersion g]
    [SheafOfModules.IsInvertible T.presheaf T.ringCatSheaf.property L]
    (hI : IsEffectiveCartierDivisor I) (hJ : IsEffectiveCartierDivisor J)
    (e : (Scheme.Modules.pullback g).obj L ≅ ratioModule I J)
    (hπ : Irreducible π) (hs : Function.Surjective ρ) (hr : ρ π = 0)
    (h : IsPullback g p₀ p (Spec.map (CommRingCat.ofHom (truncRed ρ hr (Nat.succ_pos (2*r))))))
    (x : S) : ∃ U : T.Opens, g x ∈ U ∧ Nonempty (Chart I J e U) := by
  let n := Nat.succ_pos (2*r)
  have hk := truncRed_ker hs hπ hr n
  have hsur := truncRed_surjective hs hr n
  have hn : RingHom.ker (truncRed ρ hr n) ≤ nilradical (Trunc π (2*r+1)) := by
    rw [hk, Ideal.span_singleton_le_iff_mem, mem_nilradical]
    refine ⟨2*r+1, ?_⟩
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hg := isHomeomorph_of_nilpotent_coefficient_change _ hsur hn h
  let : Stacks.SheafOfModules.IsInvertible T.presheaf T.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr inferInstance
  have : SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property
      ((Scheme.Modules.pullback g).obj L) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp
      (Stacks.InvertiblePullback.isInvertible_pullback_ringCatSheaf g L)
  obtain ⟨U,hx,s,w,hw⟩ := generators_over_pullback (L := L) g (g x)
  obtain ⟨V,hV,hxV,hVU,⟨C⟩,⟨D⟩⟩ := simultaneous hg hI hJ x hx
  have hw' : (narrow (g.preimage_mono hVU) w).val =
      pullbackUnitSections g L V (narrow hVU s).val := by
    change resL (L := (Scheme.Modules.pullback g).obj L) (g.preimage_mono hVU) w.val = _
    rw [hw]
    exact (pullbackUnitSections_naturality g L hVU s.val).symm
  obtain ⟨z,hz⟩ := lift_generator e _ _ hw' (C.difference D) (g.app_surjective V hV)
    (affine_fibre_kernel _ _ hsur hk h V hV) (parameter_nil p V)
  exact ⟨V,hxV,⟨⟨hV,C,D,z,hz⟩⟩⟩

end HartshorneC.Ratios

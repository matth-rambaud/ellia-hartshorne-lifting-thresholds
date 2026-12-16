module

public import HartshorneC.IncidenceOddHorizontalJet
public import HartshorneC.FullPrimeCurveInterpolation
public import HartshorneC.PinchCurveBertini

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace HartshorneC

universe u

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- On a discrete scheme, arbitrary stalk elements of a module glue to a
global section. -/
theorem exists_sections_with_stalks_of_discrete
    {Y : Scheme.{u}} [DiscreteTopology Y] (M : Y.Modules)
    (v : ∀ y : Y, M.presheaf.stalk y) :
    ∃ t : Γ(M, ⊤), ∀ y : Y, (M.presheaf.Γgerm y).hom t = v y := by
  classical
  let U (y : Y) : Y.Opens := ⟨{y}, isOpen_discrete _⟩
  have hy (y : Y) : y ∈ U y := rfl
  choose V hV sv hsv using fun y => TopCat.Presheaf.exists_germ_eq M.presheaf (v y)
  have hUV (y : Y) : U y ≤ V y := Set.singleton_subset_iff.mpr (hV y)
  let s (y : Y) : Γ(M, U y) := M.presheaf.map (homOfLE (hUV y)).op (sv y)
  have hsg (y : Y) : (M.presheaf.germ (U y) y (hy y)).hom (s y) = v y :=
    (TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE (hUV y)) y (hy y) (sv y)).trans (hsv y)
  have hcompat : TopCat.Presheaf.IsCompatible M.presheaf U s := by
    intro i j
    by_cases h : i = j
    · subst j
      rfl
    · apply TopCat.Presheaf.section_ext ⟨M.presheaf, M.isSheaf⟩
      intro z hz
      exact (h (hz.1.symm.trans hz.2)).elim
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    ⟨M.presheaf, M.isSheaf⟩ U ⊤ (fun _ => homOfLE le_top)
    (fun y _ => Opens.mem_iSup.mpr ⟨y, hy y⟩) s hcompat
  refine ⟨t, fun y => ?_⟩
  rw [← TopCat.Presheaf.Γgerm_res_apply (i := homOfLE (le_top : U y ≤ ⊤))
    M.presheaf y (hy y) t, ht y]
  exact hsg y

open Stacks.Divisors Stacks.ModuleStalk Stacks.Ample
open scoped Stacks.ModuleStalk
open HartshorneC.OddHorizontalJet

/-- A horizontal jet of value one at each point of a discrete first
infinitesimal neighborhood gives a nowhere-vanishing global section there.
Any section extending it has the chosen horizontal jet in the prescribed
stalk frame. -/
theorem exists_sections_horizontal_on_first_neighbourhood
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (B : X.IdealSheafData)
    [DiscreteTopology B.subscheme]
    (hclosed : ∀ y : B.subscheme, IsClosed ({B.subschemeι y} : Set X))
    (hker : ∀ y : B.subscheme, RingHom.ker (B.subschemeι.stalkMap y).hom ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk (B.subschemeι y)) ^ 2)
    (L : X.Modules) [IsInvertibleModule X L]
    (b : ∀ y : B.subscheme, L.presheaf.stalk (B.subschemeι y))
    (hb : ∀ y, IsStalkBasis L (B.subschemeι y) (b y))
    (ω : ∀ y : B.subscheme, StalkResidueDifferentials f (B.subschemeι y)) :
    ∃ t : Γ((Scheme.Modules.pullback B.subschemeι).obj L, ⊤),
      (∀ y : B.subscheme, y ∈ nonvanishingLocus _ t) ∧
      ∀ s : Γ(L, ⊤), pullbackGlobalSections B.subschemeι L s = t →
        ∀ (y : B.subscheme) (a : X.presheaf.stalk (B.subschemeι y)),
          a • b y = (L.presheaf.Γgerm (B.subschemeι y)).hom s →
            IsHorizontalStalkJet f (B.subschemeι y) 1 (ω y) a := by
  choose a haUnit _ ha using fun y : B.subscheme =>
    exists_unit_horizontal_stalkJet f (B.subschemeι y) (hclosed y) 1 one_ne_zero (ω y)
  let g := B.subschemeι
  let L' := (Scheme.Modules.pullback g).obj L
  let b' (y : B.subscheme) := pullbackStalk g L y (b y)
  have hb' (y : B.subscheme) : IsStalkBasis L' y (b' y) := (hb y).pullbackStalk
  let v (y : B.subscheme) : L'.presheaf.stalk y := (g.stalkMap y).hom (a y) • b' y
  obtain ⟨t, ht⟩ := exists_sections_with_stalks_of_discrete L' v
  refine ⟨t, ?_, ?_⟩
  · intro y
    rw [mem_nonvanishingLocus_iff, ht]
    change (g.stalkMap y).hom (a y) • b' y ∉ maximalSmul L' y
    rw [smul_mem_maximalSmul_iff, not_or]
    exact ⟨not_not_intro ((haUnit y).map (g.stalkMap y).hom),
      Stacks.SectionProduct.notMem_maximalSmul_of_generates L' y
        (fun w => ((hb' y).surjective w).imp fun _ h => h.symm)⟩
  · intro s hs y c hc
    apply (ha y c).mpr
    have hgerm := pullbackStalk_germ g L y ⊤ trivial s
    have hg : pullbackStalk g L y ((L.presheaf.Γgerm (g y)).hom s) =
        (L'.presheaf.Γgerm y).hom (pullbackGlobalSections g L s) := by
      rw [pullbackGlobalSections_eq_unit]
      exact hgerm
    rw [← hc, pullbackStalk_smul, hs, ht] at hg
    have heq : (g.stalkMap y).hom c = (g.stalkMap y).hom (a y) := (hb' y).injective hg
    apply hker y
    rw [RingHom.mem_ker, map_sub, heq, sub_self]

/-- The first infinitesimal neighborhood of a finite closed support is
discrete, and its local ring maps kill only elements in the squared maximal
ideal. These are the geometric conditions used to glue the horizontal jets. -/
theorem square_finite_support_jet_conditions
    {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : (I.support : Set X).Finite)
    (hclosed : ∀ x ∈ I.support, IsClosed ({x} : Set X)) :
    DiscreteTopology (I ^ 2).subscheme ∧
      (∀ y : (I ^ 2).subscheme, IsClosed ({(I ^ 2).subschemeι y} : Set X)) ∧
      ∀ y : (I ^ 2).subscheme, RingHom.ker ((I ^ 2).subschemeι.stalkMap y).hom ≤
        IsLocalRing.maximalIdeal (X.presheaf.stalk ((I ^ 2).subschemeι y)) ^ 2 := by
  let B := I ^ 2
  let g := B.subschemeι
  have hr : Set.range g = (I.support : Set X) := by
    rw [B.range_subschemeι]
    exact congrArg SetLike.coe (Scheme.IdealSheafData.support_pow I 2 (by decide))
  have hs (y : B.subscheme) : g y ∈ I.support := by
    change g y ∈ (I.support : Set X)
    rw [← hr]
    exact Set.mem_range_self y
  have he := g.isClosedEmbedding.injective
  let : Finite (I.support : Set X) := hI
  have : Finite B.subscheme := Finite.of_injective
    (fun y => (⟨g y, hs y⟩ : (I.support : Set X)))
    (fun _ _ h => he (congrArg Subtype.val h))
  have hcls : ∀ y : B.subscheme, IsClosed ({y} : Set B.subscheme) := by
    intro y
    have hpre : g ⁻¹' ({g y} : Set X) = ({y} : Set B.subscheme) := by
      ext z
      exact he.eq_iff
    rw [← hpre]
    exact (hclosed _ (hs y)).preimage g.continuous
  refine ⟨DiscreteTopology.of_finite_of_isClosed_singleton hcls,
    fun y => hclosed _ (hs y), ?_⟩
  intro y
  let x := g y
  have hbase : IdealSheafData.stalk I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    have htop : IdealSheafData.stalk I x ≠ ⊤ := fun heq =>
      (IdealSheafData.stalk_eq_top_iff_not_mem_support I x).mp heq (hs y)
    exact IsLocalRing.le_maximalIdeal htop
  rw [IdealSheafData.ker_stalkMap_subschemeι, IdealSheafData.stalk_pow]
  exact Ideal.pow_right_mono hbase 2

/-- Glue the local horizontal stalk classes on the square of a finite
closed support, with value one in the chosen frames. -/
theorem exists_sections_horizontal_on_square_finite_support
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (I : X.IdealSheafData)
    (hI : (I.support : Set X).Finite)
    (hclosed : ∀ x ∈ I.support, IsClosed ({x} : Set X))
    (L : X.Modules) [IsInvertibleModule X L]
    (b : ∀ y : (I ^ 2).subscheme, L.presheaf.stalk ((I ^ 2).subschemeι y))
    (hb : ∀ y, IsStalkBasis L ((I ^ 2).subschemeι y) (b y))
    (ω : ∀ y : (I ^ 2).subscheme, StalkResidueDifferentials f ((I ^ 2).subschemeι y)) :
    let B := I ^ 2
    ∃ t : Γ((Scheme.Modules.pullback B.subschemeι).obj L, ⊤),
      (∀ y : B.subscheme, y ∈ nonvanishingLocus _ t) ∧
      ∀ s : Γ(L, ⊤), pullbackGlobalSections B.subschemeι L s = t →
        ∀ (y : B.subscheme) (a : X.presheaf.stalk (B.subschemeι y)),
          a • b y = (L.presheaf.Γgerm (B.subschemeι y)).hom s →
            IsHorizontalStalkJet f (B.subschemeι y) 1 (ω y) a := by
  obtain ⟨hdis, hcl, hker⟩ := square_finite_support_jet_conditions I hI hclosed
  exact exists_sections_horizontal_on_first_neighbourhood f (I ^ 2) hcl hker L b hb ω

#print axioms exists_sections_horizontal_on_square_finite_support
#print axioms square_finite_support_jet_conditions
#print axioms exists_sections_horizontal_on_first_neighbourhood
#print axioms exists_sections_with_stalks_of_discrete

end HartshorneC

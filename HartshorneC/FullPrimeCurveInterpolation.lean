module

public import StacksFrontier.AlgebraicGeometry.Modules.InvertibleStalkFree
public import HartshorneC.FullPrimeCurveDiscrete
public import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicSectionPullback
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.TestModuleStalk

/-! Simultaneous interpolation modulo powers of the maximal ideals at finitely
many closed points of the prime-field surface. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace IsLocalRing
open Stacks.Divisors Stacks.ProjectiveCohomology Stacks.Ample

namespace HartshorneC.Full

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem pullbackStalk_Γgerm {Z X : Scheme} (j : Z ⟶ X) (L : X.Modules) (z : Z) (s : Γ(L, ⊤)) :
    pullbackStalk j L z ((L.presheaf.Γgerm (j z)).hom s) =
      (((Scheme.Modules.pullback j).obj L).presheaf.Γgerm z).hom (pullbackGlobalSections j L s) := by
  rw [pullbackGlobalSections_eq_unit]
  exact pullbackStalk_germ j L z ⊤ trivial s

private theorem stalkMap_coord_eq {Z X : Scheme} (j : Z ⟶ X) (L : X.Modules) (z : Z)
    {m : L.presheaf.stalk (j z)} (hm : IsStalkBasis L (j z) m) (c : X.presheaf.stalk (j z))
    (s : Γ(L, ⊤))
    (h : (((Scheme.Modules.pullback j).obj L).presheaf.Γgerm z).hom (pullbackGlobalSections j L s) =
      pullbackStalk j L z (c • m)) :
    (j.stalkMap z).hom (hm.coord ((L.presheaf.Γgerm (j z)).hom s)) = (j.stalkMap z).hom c := by
  let w := (L.presheaf.Γgerm (j z)).hom s
  have hp := hm.pullbackStalk (p := j) (x := z)
  apply hp.injective
  calc
    (j.stalkMap z).hom (hm.coord w) • pullbackStalk j L z m =
        pullbackStalk j L z (hm.coord w • m) := (pullbackStalk_smul j L z _ _).symm
    _ = pullbackStalk j L z w := congrArg _ (hm.smul_coord w)
    _ = pullbackStalk j L z (c • m) := (pullbackStalk_Γgerm j L z s).trans h
    _ = (j.stalkMap z).hom c • pullbackStalk j L z m := pullbackStalk_smul j L z c m

private theorem ker_stalkMap_subschemeι_pow_le_maximalIdeal_pow {X : Scheme} (J : X.IdealSheafData)
    (r : ℕ) (z : (J ^ (r + 1)).subscheme) :
    RingHom.ker ((J ^ (r + 1)).subschemeι.stalkMap z).hom ≤
      maximalIdeal (X.presheaf.stalk ((J ^ (r + 1)).subschemeι z)) ^ (r + 1) := by
  let j := (J ^ (r + 1)).subschemeι
  let g := (j.stalkMap z).hom
  have hker : RingHom.ker g ≤ maximalIdeal (X.presheaf.stalk (j z)) := by
    intro a ha
    rw [← maximalIdeal_comap g, Ideal.mem_comap, RingHom.mem_ker.mp ha]
    exact zero_mem _
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (j z)) isOpen_univ
  have hpow : RingHom.ker g = ((J.ideal ⟨U, hU⟩).map
      (X.presheaf.germ U (j z) hxU).hom) ^ (r + 1) := by
    change RingHom.ker ((J ^ (r + 1)).subschemeι.stalkMap z).hom = _
    rw [IdealSheafData.ker_stalkMap_subschemeι, IdealSheafData.stalk_eq_map_germ _ _ ⟨U, hU⟩ hxU,
      Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, Ideal.map_pow]
  rw [hpow] at hker ⊢
  exact Ideal.pow_right_mono (Ideal.IsPrime.le_of_pow_le hker) _

/-- Surjective restriction to the finite thickening lets one prescribe
coordinates modulo the maximal-ideal powers at all its points. -/
theorem interpolate_stalkCoordinates_of_surjective_restriction
    {S : Scheme} (L : S.Modules) (T : Finset S) (hT : ∀ x ∈ T, IsClosed ({x} : Set S))
    (r : ℕ) (hres : Function.Surjective (pullbackGlobalSections
      (finiteClosedPointIdeal T hT ^ (r + 1)).subschemeι L))
    (m : ∀ x : T, L.presheaf.stalk x.val) (hm : ∀ x : T, IsStalkBasis L x.val (m x))
    (c : ∀ x : T, S.presheaf.stalk x.val) :
    ∃ s : Γ(L, ⊤), ∀ x : T,
      (hm x).coord ((L.presheaf.Γgerm x.val).hom s) - c x ∈
        maximalIdeal (S.presheaf.stalk x.val) ^ (r + 1) := by
  let J := finiteClosedPointIdeal T hT
  let I := J ^ (r + 1)
  let Z := I.subscheme
  let j := I.subschemeι
  have hrange : Set.range j = (T : Set S) := range_finiteClosedPointIdeal_pow T hT r
  let label (z : Z) : T := ⟨j z, by rw [← Finset.mem_coe, ← hrange]; exact Set.mem_range_self z⟩
  have hlabel : Function.Surjective label := by
    intro x
    have hmem : x.val ∈ Set.range j := hrange.symm ▸ x.property
    obtain ⟨z, hz⟩ := hmem
    exact ⟨z, Subtype.ext hz⟩
  have : DiscreteTopology Z := discreteTopology_finiteClosedPointIdeal_pow T hT r
  obtain ⟨t, ht⟩ := exists_globalSection_of_discrete_germs ((Scheme.Modules.pullback j).obj L)
    (fun z => pullbackStalk j L z (c (label z) • m (label z)))
  obtain ⟨s, rfl⟩ := hres t
  refine ⟨s, ?_⟩
  intro x
  obtain ⟨z, rfl⟩ := hlabel x
  apply ker_stalkMap_subschemeι_pow_le_maximalIdeal_pow J r z
  rw [RingHom.mem_ker, map_sub, sub_eq_zero]
  exact stalkMap_coord_eq j L z (hm (label z)) (c (label z)) s (ht z)

/-- For every sufficiently high twist, the sections realize arbitrary
coordinates modulo the prescribed positive power of each closed point's
maximal ideal. The bound is independent of the choices of stalk bases. -/
theorem exists_interpolate_stalkCoordinates_positiveCartierClass
    {k : Type} [Field k] {d : ℕ} (q : grading k d)
    (M : (projectiveHypersurface q).Modules) [IsInvertibleModule (projectiveHypersurface q) M]
    (T : Finset (projectiveHypersurface q)) (hT : ∀ x ∈ T, IsClosed ({x} : Set (projectiveHypersurface q)))
    (r : ℕ) :
    ∃ b : ℕ, ∀ n : ℕ, b ≤ n →
      let S := projectiveHypersurface q
      let L := positiveCartierClass q M n
      ∀ (m : ∀ x : T, L.presheaf.stalk x.val) (hm : ∀ x : T, IsStalkBasis L x.val (m x))
        (c : ∀ x : T, S.presheaf.stalk x.val),
      ∃ s : Γ(L, ⊤), ∀ x : T,
        (hm x).coord ((L.presheaf.Γgerm x.val).hom s) - c x ∈
          maximalIdeal (S.presheaf.stalk x.val) ^ (r + 1) := by
  obtain ⟨b, hb⟩ := exists_surjective_pullbackGlobalSections_positiveCartierClass q
    (finiteClosedPointIdeal T hT ^ (r + 1)).subschemeι M
  exact ⟨b, fun n hn => interpolate_stalkCoordinates_of_surjective_restriction _ T hT r (hb n hn)⟩

#print axioms interpolate_stalkCoordinates_of_surjective_restriction
#print axioms exists_interpolate_stalkCoordinates_positiveCartierClass

end HartshorneC.Full

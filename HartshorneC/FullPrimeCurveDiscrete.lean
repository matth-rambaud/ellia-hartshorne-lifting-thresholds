module

public import HartshorneC.FullPrimeCurveRestriction

/-! Sections on the thickenings of finite sets of closed points. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace HartshorneC.Full

/-- A sheaf on a discrete scheme has a global section with any given family
of germs. -/
theorem exists_globalSection_of_discrete_germs {Z : Scheme} [DiscreteTopology Z]
    (L : Z.Modules) (c : ∀ z : Z, L.presheaf.stalk z) :
    ∃ s : Γ(L, ⊤), ∀ z : Z, (L.presheaf.Γgerm z).hom s = c z := by
  let U (z : Z) : Z.Opens := ⟨{z}, isOpen_discrete _⟩
  have hz (z : Z) : z ∈ U z := Set.mem_singleton z
  have hlocal (z : Z) : ∃ t : Γ(L, U z), (L.presheaf.germ (U z) z (hz z)).hom t = c z := by
    obtain ⟨V, hV, a, ha⟩ := L.presheaf.exists_germ_eq (c z)
    let h : U z ⟶ V := homOfLE (Set.singleton_subset_iff.mpr hV)
    exact ⟨L.presheaf.map h.op a, (L.presheaf.germ_res_apply h z (hz z) a).trans ha⟩
  choose a ha using hlocal
  let F : TopCat.Sheaf Ab Z := ⟨L.presheaf, L.isSheaf⟩
  have hcompat : TopCat.Presheaf.IsCompatible F.obj U a := by
    intro i j
    by_cases h : i = j
    · subst j
      rfl
    · apply TopCat.Presheaf.section_ext F (U i ⊓ U j)
      intro x hx
      exact (h ((Set.mem_singleton_iff.mp hx.1).symm.trans (Set.mem_singleton_iff.mp hx.2))).elim
  obtain ⟨s, hs, -⟩ := F.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top)
    (fun z _ => Opens.mem_iSup.mpr ⟨z, hz z⟩) a hcompat
  refine ⟨s, fun z => ?_⟩
  exact (L.presheaf.germ_res_apply (homOfLE le_top : U z ⟶ ⊤) z (hz z) s).symm.trans
    ((congrArg (fun t => (L.presheaf.germ (U z) z (hz z)).hom t) (hs z)).trans (ha z))

/-- The ideal of a finite collection of closed points. -/
def finiteClosedPointIdeal {X : Scheme} (T : Finset X) (hT : ∀ x ∈ T, IsClosed ({x} : Set X)) :
    X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨T, by
    have he : (↑T : Set X) = ⋃ x ∈ T, ({x} : Set X) := by ext x; simp
    rw [he]
    exact isClosed_biUnion_finset hT⟩

/-- Every positive-power thickening of a finite closed set has the same
underlying set. -/
theorem range_finiteClosedPointIdeal_pow {X : Scheme} (T : Finset X)
    (hT : ∀ x ∈ T, IsClosed ({x} : Set X)) (r : ℕ) :
    Set.range (finiteClosedPointIdeal T hT ^ (r + 1)).subschemeι = (T : Set X) := by
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_pow_succ]
  exact Scheme.IdealSheafData.coe_support_vanishingIdeal _

/-- A positive-power thickening of a finite closed set is discrete. -/
theorem discreteTopology_finiteClosedPointIdeal_pow {X : Scheme} (T : Finset X)
    (hT : ∀ x ∈ T, IsClosed ({x} : Set X)) (r : ℕ) :
    DiscreteTopology (finiteClosedPointIdeal T hT ^ (r + 1)).subscheme := by
  let I := finiteClosedPointIdeal T hT ^ (r + 1)
  let j := I.subschemeι
  have hj : Set.range j = (T : Set X) := range_finiteClosedPointIdeal_pow T hT r
  have hmem (z : I.subscheme) : j z ∈ T := by rw [← Finset.mem_coe, ← hj]; exact Set.mem_range_self z
  have hinj : Function.Injective j := j.isClosedEmbedding.injective
  have : Finite I.subscheme := Finite.of_injective (fun z => (⟨j z, hmem z⟩ : T))
    (fun _ _ h => hinj (congrArg Subtype.val h))
  have : T1Space I.subscheme := ⟨fun z => by
    have he : j ⁻¹' {j z} = ({z} : Set I.subscheme) := by
      ext y
      exact hinj.eq_iff
    rw [← he]
    exact (hT (j z) (hmem z)).preimage j.continuous⟩
  infer_instance

#print axioms exists_globalSection_of_discrete_germs
#print axioms discreteTopology_finiteClosedPointIdeal_pow

end HartshorneC.Full

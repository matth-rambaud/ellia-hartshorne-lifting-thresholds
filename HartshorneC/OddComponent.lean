module

public import HartshorneC.OddWittDescent
public import HartshorneC.PinchLineSplit

/-! A single obstructed open and closed component suffices after base change. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace HartshorneC

set_option backward.isDefEq.respectTransparency false

theorem HasFlatEmbeddedLift.clopen
    {A k : Type} [CommRing A] [CommRing k] {red : A →+* k}
    (hred : Function.Surjective red) (hker : RingHom.ker red ≤ nilradical A)
    {C T : Scheme} {i : C ⟶ P3 (.of k)}
    (h : HasFlatEmbeddedLift i (CommRingCat.ofHom red))
    (e : T ⟶ C) [IsOpenImmersion e] (he : IsClosed (Set.range e)) :
    HasFlatEmbeddedLift (e ≫ i) (CommRingCat.ofHom red) := by
  obtain ⟨X, j, u, hj, hjflat, hp⟩ := h
  have hu := isHomeomorph_of_nilpotent_coefficient_change red hred hker
    (hp.paste_vert (ambientMap_cartesian (CommRingCat.ofHom red)))
  let U : X.Opens := ⟨u '' Set.range e, hu.isOpenMap _ e.isOpenEmbedding.isOpen_range⟩
  have himg : Set.range U.ι = u '' Set.range e := Scheme.Opens.range_ι U
  have hcl : IsClosedImmersion U.ι := IsClosedImmersion.of_isPreimmersion _
    (himg.symm ▸ hu.isClosedMap _ he)
  have hrange : Set.range (e ≫ u) ⊆ Set.range U.ι := by
    rw [himg]
    rintro y ⟨x, rfl⟩
    exact ⟨e x, ⟨x, rfl⟩, rfl⟩
  let g := IsOpenImmersion.lift U.ι (e ≫ u) hrange
  have hg : IsPullback g e U.ι u := by
    refine IsOpenImmersion.isPullback _ _ _ _ (IsOpenImmersion.lift_fac _ _ _).symm ?_
    apply Opens.ext
    change Set.preimage u (Set.range U.ι) = Set.range e
    rw [himg, Set.preimage_image_eq _ hu.injective]
  exact ⟨U.toScheme, U.ι ≫ j, g, inferInstance, by rw [Category.assoc]; infer_instance,
    hg.paste_vert hp⟩

namespace OddSplit

/-- The descended curve may have additional geometric components. -/
theorem no_zmod_square_of_witt_component
    (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
    {C Y T : Scheme} (i : C ⟶ P3 (.of (ZMod p))) (j : Y ⟶ P3 (.of k))
    (φ : ZMod p →+* k) (v : Y ⟶ C)
    (hc : IsPullback v j i (ambientMap (CommRingCat.ofHom φ)))
    (e : T ⟶ Y) [IsOpenImmersion e] (he : IsClosed (Set.range e))
    (hn : ¬ HasFlatEmbeddedLift (e ≫ j) (CommRingCat.ofHom (OddLegendre.wittReduction p k))) :
    ∀ q : ZMod (p ^ 2) →+* ZMod p, ¬ HasFlatEmbeddedLift i (CommRingCat.ofHom q) := by
  apply no_zmod_square_of_witt_obstruction p k i j φ v hc
  intro hl
  apply hn
  apply hl.clopen (OddLegendre.wittReduction_surjective p k) _ e he
  intro x hx
  exact mem_nilradical.mpr ⟨2, IncidenceLegendre.sq_eq_zero_of_wittReduction_eq_zero p k
    (RingHom.mem_ker.mp hx)⟩

#print axioms no_zmod_square_of_witt_component

end OddSplit
end HartshorneC

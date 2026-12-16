module

public import HartshorneC.PinchOddDescentField
public import HartshorneC.OddShearFrobenius

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HartshorneC.OddSplit

/-- Extending scalars through a coefficient automorphism moves the embedded
image by its projective action. -/
theorem range_conjugateEmbedding_comp
    {K k : Type} [Field K] [Field k] {C : Scheme}
    (i : C ⟶ P3 (.of K)) (σ : K →+* k) (f : CommRingCat.of k ≅ CommRingCat.of k) :
    Set.range (conjugateEmbedding i (f.hom.hom.comp σ)) =
      OddGrid.pointAction (OddGrid.ambientIso f) '' Set.range (conjugateEmbedding i σ) := by
  let g := OddGrid.ambientIso f
  let τ := f.hom.hom.comp σ
  have hc : g.hom ≫ ambientMap (CommRingCat.ofHom τ) = ambientMap (CommRingCat.ofHom σ) := by
    change g.hom ≫ ambientMap (CommRingCat.ofHom σ ≫ f.hom) = _
    rw [ambientMap_comp]
    exact Iso.hom_inv_id_assoc g _
  have hp := (conjugateEmbedding_cartesian i σ).flip
  have hs : IsPullback g.hom (ambientMap (CommRingCat.ofHom σ))
      (ambientMap (CommRingCat.ofHom τ)) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simpa using hc⟩
  have hτ : IsPullback (pullback.fst (i ≫ structureMap (.of K))
      (Spec.map (CommRingCat.ofHom σ))) (conjugateEmbedding i σ ≫ g.hom) i
        (ambientMap (CommRingCat.ofHom τ)) := by
    simpa using (hp.paste_horiz hs).flip
  let h := conjugateEmbedding_cartesian i τ
  let e := h.isoPullback ≪≫ hτ.isoPullback.symm
  have he : e.hom ≫ conjugateEmbedding i σ ≫ g.hom = conjugateEmbedding i τ := by
    change (h.isoPullback.hom ≫ hτ.isoPullback.inv) ≫
      (conjugateEmbedding i σ ≫ g.hom) = _
    rw [Category.assoc, IsPullback.isoPullback_inv_snd, IsPullback.isoPullback_hom_snd]
  have hset : Set.range (e.hom ≫ (conjugateEmbedding i σ ≫ g.hom)) =
      Set.range (conjugateEmbedding i σ ≫ g.hom) := by
    simp only [show ⇑(e.hom ≫ (conjugateEmbedding i σ ≫ g.hom)) =
      ⇑(conjugateEmbedding i σ ≫ g.hom) ∘ ⇑e.hom from
      funext (fun x => Scheme.Hom.comp_apply _ _ x), e.hom.surjective.range_comp]
  change Set.range (conjugateEmbedding i τ) =
    (⇑g.hom) '' Set.range (conjugateEmbedding i σ)
  rw [← he, hset]
  rw [show ⇑(conjugateEmbedding i σ ≫ g.hom) = ⇑g.hom ∘ ⇑(conjugateEmbedding i σ) from
    funext (fun x => Scheme.Hom.comp_apply _ _ x), Set.range_comp]

/-- The projective Frobenius orbit of an image is its orbit under iterated
Frobenius on the coefficient embedding. -/
theorem range_conjugateEmbedding_frobenius
    (p : ℕ) [Fact p.Prime] {K k : Type} [Field K] [Field k]
    [CharP k p] [PerfectRing k p] {C : Scheme}
    (i : C ⟶ P3 (.of K)) (σ : K →+* k) (n : ℕ) :
    Set.range (conjugateEmbedding i (Nat.rec σ
      (fun _ τ => (frobenius k p).comp τ) n)) =
      (OddGrid.pointAction (OddGrid.phi p k))^[n] '' Set.range (conjugateEmbedding i σ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ', Set.image_comp, ← ih]
    exact range_conjugateEmbedding_comp i _
      (frobeniusEquiv k p).toCommRingCatIso

private theorem coe_frobeniusAlgHom_pow_comp
    (p : ℕ) [Fact p.Prime] {K k : Type} [Field K] [Field k]
    [CharP k p] [Algebra (ZMod p) K] [Algebra (ZMod p) k]
    (ι : K →ₐ[ZMod p] k) (n : ℕ) :
    (ι.comp (FiniteField.frobeniusAlgHom (ZMod p) K ^ n)).toRingHom =
      Nat.rec ι.toRingHom (fun _ τ => (frobenius k p).comp τ) n := by
  let φ := FiniteField.frobeniusAlgHom (ZMod p) K
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  induction n with
  | zero => ext x; rfl
  | succ n ih =>
    rw [pow_succ']
    change (ι.comp (φ * φ ^ n)).toRingHom = (frobenius k p).comp _
    rw [← ih]
    ext x
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.comp_apply,
      AlgHom.mul_apply, φ, FiniteField.coe_frobeniusAlgHom, hcard,
      map_pow, frobenius_def, RingHom.comp_apply]

/-- A projective embedding defined over a finite field is fixed by the
degree-th Frobenius power on geometric ranges. -/
theorem range_conjugateEmbedding_frobenius_period
    (p : ℕ) [Fact p.Prime] (K k : Type) [Field K] [Finite K] [Field k]
    [CharP k p] [PerfectRing k p] [Algebra (ZMod p) K] [Algebra (ZMod p) k]
    {C : Scheme} (i : C ⟶ P3 (.of K)) (ι : K →ₐ[ZMod p] k) :
    (OddGrid.pointAction (OddGrid.phi p k))^[Module.finrank (ZMod p) K] ''
      Set.range (conjugateEmbedding i ι.toRingHom) =
        Set.range (conjugateEmbedding i ι.toRingHom) := by
  rw [← range_conjugateEmbedding_frobenius, ← coe_frobeniusAlgHom_pow_comp,
    ← FiniteField.orderOf_frobeniusAlgHom, pow_orderOf_eq_one]
  rfl

/-- The projective Frobenius iterates indexed by the degree enumerate the
ranges of all scalar conjugates of a finite-field curve. -/
theorem pairwise_disjoint_conjugates_of_frobenius
    (p : ℕ) [Fact p.Prime] (K k : Type) [Field K] [Finite K] [Field k]
    [CharP k p] [PerfectRing k p] [Algebra (ZMod p) K] [Algebra (ZMod p) k]
    [FiniteDimensional (ZMod p) K] [Algebra.IsSeparable (ZMod p) K] [Normal (ZMod p) k]
    {C : Scheme} (i : C ⟶ P3 (.of K)) (ι : K →ₐ[ZMod p] k)
    (hd : Pairwise fun a b : Fin (Module.finrank (ZMod p) K) =>
      Disjoint ((OddGrid.pointAction (OddGrid.phi p k))^[a.val] ''
          Set.range (conjugateEmbedding i ι.toRingHom))
        ((OddGrid.pointAction (OddGrid.phi p k))^[b.val] ''
          Set.range (conjugateEmbedding i ι.toRingHom))) :
    Pairwise fun σ τ : K →ₐ[ZMod p] k =>
      Disjoint (Set.range (conjugateEmbedding i σ.toRingHom))
        (Set.range (conjugateEmbedding i τ.toRingHom)) := by
  let F := ZMod p
  let φ := FiniteField.frobeniusAlgHom F K
  let j := fun n : Fin (Module.finrank F K) => ι.comp (φ ^ n.val)
  have hj : Function.Injective j := by
    intro a b hab
    apply (FiniteField.bijective_frobeniusAlgHom_pow F K).1
    ext x
    exact ι.injective (DFunLike.congr_fun hab x)
  have hs : Function.Surjective j := (hj.bijective_of_nat_card_le (by
    rw [Stacks.FieldTheory.natCard_algHom_eq_finrank F K k ι, Nat.card_fin])).2
  have hsets (a : Fin (Module.finrank F K)) :
      Set.range (conjugateEmbedding i (j a).toRingHom) =
        (OddGrid.pointAction (OddGrid.phi p k))^[a.val] ''
          Set.range (conjugateEmbedding i ι.toRingHom) := by
    change Set.range (conjugateEmbedding i (ι.comp (φ ^ a.val)).toRingHom) = _
    rw [coe_frobeniusAlgHom_pow_comp]
    exact range_conjugateEmbedding_frobenius p i ι.toRingHom a.val
  intro σ τ hne
  obtain ⟨a, rfl⟩ := hs σ
  obtain ⟨b, rfl⟩ := hs τ
  rw [hsets, hsets]
  exact hd (fun h => hne (congrArg j h))

#print axioms pairwise_disjoint_conjugates_of_frobenius

end HartshorneC.OddSplit

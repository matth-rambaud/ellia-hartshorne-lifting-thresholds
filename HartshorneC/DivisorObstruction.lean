module

public import HartshorneC.PinchLineIntersectionMarked

/-! A pair of effective Cartier lifts of the two colour classes is impossible
past the ramification index. No crossings have to be chosen on the lift. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Divisors Stacks.ProjectiveCohomology

namespace HartshorneC

/-- The clopen labels of a closed subscheme of a surface. -/
structure LineComponents {K : Type} [Field K] {S : Scheme} {ι : Type}
    (i : S ⟶ polynomialP3 (.of K)) (I : S.IdealSheafData)
    {L : ι → LineFrame K} (P : ∀ a, (L a).UnitMinor) where
  line : ι → (polynomialP1 (.of K) ⟶ I.subscheme)
  open_line : ∀ a, IsOpenImmersion (line a)
  hom : ∀ a, line a ≫ I.subschemeι ≫ i = (P a).embedding
  cover : Stacks.Chow.IsClopenDecomposition fun a ↦ (line a).opensRange

attribute [instance] LineComponents.open_line

/-- Form the special fibre of a Cartier subscheme inside the ambient
projective space from its ideal on the lifted surface. -/
theorem subscheme_cartesian {S S₀ P P₀ : Scheme}
    {g : S ⟶ P} {g₀ : S₀ ⟶ P₀} {r : P₀ ⟶ P} {s : S₀ ⟶ S}
    (hc : IsPullback s g₀ g r) (I : S.IdealSheafData) (I₀ : S₀.IdealSheafData)
    (hi : I.comap s = I₀) :
    ∃ u : I₀.subscheme ⟶ I.subscheme, IsPullback u (I₀.subschemeι ≫ g₀) (I.subschemeι ≫ g) r := by
  subst I₀
  let e := I.comapIso s
  let u := e.hom ≫ pullback.snd s I.subschemeι
  have h : IsPullback (I.comap s).subschemeι u s I.subschemeι := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ e (I.comapIso_hom_fst s) rfl
    unfold u
    rw [← I.comapIso_hom_fst s, Category.assoc, pullback.condition, Category.assoc]
  exact ⟨u, h.flip.paste_vert hc⟩

namespace Configuration

variable {R k K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field k] [Field K]
    {p : ℕ} {ι : ZMod p →+* k} (D : Configuration ι) (η : k →+* K)

theorem markedLines_of_relative_divisors
    {π : R} (hπ : Irreducible π) {n : ℕ} (hn : 0 < n) {ρ : R →+* K}
    (hρ : Function.Surjective ρ) (hr : ρ π = 0)
    {S S₀ : Scheme} (g : S ⟶ polynomialP3 (.of (Trunc π n))) [IsClosedImmersion g]
    (g₀ : S₀ ⟶ polynomialP3 (.of K)) (s : S₀ ⟶ S)
    (hc : IsPullback s g₀ g (modRed (truncRed ρ hr hn)))
    (A B : S₀.IdealSheafData)
    (left : LineComponents g₀ A (D.leftUnitMinor η))
    (right : LineComponents g₀ B (D.rightUnitMinor η))
    (I J : S.IdealSheafData)
    (hI : IsRelativeEffectiveCartierDivisor (g ≫ projModelToSpec (Trunc π n) 3) I)
    (hJ : IsRelativeEffectiveCartierDivisor (g ≫ projModelToSpec (Trunc π n) 3) J)
    (hi : I.comap s = A) (hj : J.comap s = B) :
    Nonempty (D.MarkedLines η (truncRed ρ hr hn)) := by
  obtain ⟨u, hleft⟩ := subscheme_cartesian hc I A hi
  obtain ⟨v, hright⟩ := subscheme_cartesian hc J B hj
  exact ⟨D.markedLines_of_relativeCartier_divisors η hπ hn hρ hr g I J hI hJ
      hleft hright left.line right.line left.hom right.hom left.cover right.cover⟩

theorem characteristic_of_relative_divisors
    {π : R} (hπ : Irreducible π) {n : ℕ} (hn : 0 < n) {ρ : R →+* K}
    (hρ : Function.Surjective ρ) (hr : ρ π = 0)
    {S S₀ : Scheme} (g : S ⟶ polynomialP3 (.of (Trunc π n))) [IsClosedImmersion g]
    (g₀ : S₀ ⟶ polynomialP3 (.of K)) (s : S₀ ⟶ S)
    (hc : IsPullback s g₀ g (modRed (truncRed ρ hr hn)))
    (A B : S₀.IdealSheafData)
    (left : LineComponents g₀ A (D.leftUnitMinor η))
    (right : LineComponents g₀ B (D.rightUnitMinor η))
    (I J : S.IdealSheafData)
    (hI : IsRelativeEffectiveCartierDivisor (g ≫ projModelToSpec (Trunc π n) 3) I)
    (hJ : IsRelativeEffectiveCartierDivisor (g ≫ projModelToSpec (Trunc π n) 3) J)
    (hi : I.comap s = A) (hj : J.comap s = B) :
    (p : Trunc π n) = 0 := by
  obtain ⟨h⟩ := D.markedLines_of_relative_divisors η hπ hn hρ hr g g₀ s hc A B
    left right I J hI hJ hi hj
  exact D.markedLines_force_characteristic η hρ hπ hr hn h

end Configuration

end HartshorneC

module

public import HartshorneC.Ramification
public import StacksFrontier.RingTheory.DiscreteValuationRing.Existence

/-! A mixed-characteristic lift over a Noetherian local domain
induces a lift over a dominating DVR, allowing a larger residue field. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace HartshorneC

/-- A residue extension and a change of lifting ring can be made simultaneously. -/
theorem HasFlatEmbeddedLift.changeBase
    {k K L A B : CommRingCat} {C : Scheme} {i : C ⟶ P3 k}
    {f : k ⟶ K} {red : A ⟶ K} (h : HasFlatEmbeddedLift (extended i f) red)
    (g : K ⟶ L) (j : A ⟶ B) (s : B ⟶ L) (hs : red ≫ g = j ≫ s) :
    HasFlatEmbeddedLift (extended i (f ≫ g)) s := by
  obtain ⟨X, J, u, hJ, hflat, hcart⟩ := h
  have ha : IsPullback (pullback.fst i (ambientMap (f ≫ g))) (extended i (f ≫ g))
      i (ambientMap g ≫ ambientMap f) := by
    rw [← ambientMap_comp]
    exact IsPullback.of_hasPullback _ _
  have hleft := embedded_pullback_special_fibre i (ambientMap f) (ambientMap g)
    (extended i (f ≫ g)) (pullback.fst i (ambientMap (f ≫ g))) ha
  have hbig := hleft.paste_horiz hcart
  rw [← ambientMap_comp red g, hs, ambientMap_comp j s] at hbig
  exact exists_flat_embedded_baseChange J (ambientMap j) (structureMap A)
    (structureMap B) (Spec.map j) (ambientMap_cartesian j) (ambientMap s)
    (extended i (f ≫ g)) _ hbig

theorem residue_factor {R A K : Type} [CommRing R] [IsLocalRing R]
    [CommRing A] [IsLocalRing A] [Field K]
    (red : R →+* K) (hr : Function.Surjective red) (j : R →+* A) [IsLocalHom j] :
    ∃ g : K →+* ResidueField A, g.comp red = (residue A).comp j := by
  have hle : RingHom.ker red ≤ RingHom.ker ((residue A).comp j) := by
    rw [ker_eq_maximalIdeal red hr]
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, residue_eq_zero_iff, mem_maximalIdeal]
    exact fun hu => (mem_maximalIdeal x).mp hx (isUnit_of_map_unit j x hu)
  exact ⟨red.liftOfSurjective hr ⟨_, hle⟩, RingHom.liftOfSurjective_comp red hr _⟩

/-- The nonexistence of a DVR lift also excludes lifts over arbitrary
Noetherian local domains of characteristic zero. -/
theorem NoCharZeroLift.no_noetherian_lift
    {k : Type} [Field k] {C : Scheme} {i : C ⟶ P3 (.of k)}
    (h : NoCharZeroLift i) {p : ℕ} [CharP k p] (hp : p.Prime)
    {K : Type} [Field K] (f : k →+* K)
    {R : Type} [CommRing R] [IsDomain R] [CharZero R] [IsLocalRing R]
    [IsNoetherianRing R] (red : R →+* K) (hr : Function.Surjective red) :
    ¬ HasFlatEmbeddedLift (extended i (CommRingCat.ofHom f)) (CommRingCat.ofHom red) := by
  intro hl
  have hnf : ¬ IsField R := by
    intro hf
    let := hf.toField
    have hz : red (p : R) = red 0 := by
      rw [map_natCast, map_zero, ← map_natCast f p, CharP.cast_eq_zero k p, map_zero]
    exact Nat.cast_ne_zero.mpr hp.ne_zero (red.injective hz)
  obtain ⟨B, hB, _, hloc⟩ :=
    exists_isDiscreteValuationRing_isFractionRing_of_not_isField
      (L := FractionRing R) (FractionRing R) hnf
  obtain ⟨g, hg⟩ := residue_factor red hr (algebraMap R B)
  apply h (ResidueField B) (g.comp f) B (residue B) residue_surjective
  apply hl.changeBase (CommRingCat.ofHom g) (CommRingCat.ofHom (algebraMap R B))
  rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hg]

end HartshorneC

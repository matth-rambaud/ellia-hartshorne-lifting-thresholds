module

public import HartshorneC.PinchLineConfiguration

/-! Marked line lifts in projective space over a truncated DVR. -/

@[expose] public noncomputable section

namespace HartshorneC.Configuration

variable {p : ℕ} {k K R A : Type} [Field k] [Field K] [CommRing R] [CommRing A]
    {ι : ZMod p →+* k} (D : Configuration ι) (η : k →+* K)

/-- Each component is flat with its specified embedded special fibre.
Only the marked intersections are required to have common sections. -/
structure MarkedLines (s : A →+* K) where
  left : ∀ i, ProjectiveLineLift s ((D.leftLine i).map η)
  right : ∀ L, ProjectiveLineLift s ((D.rightLine L).map η)
  crossing : ∀ i L, edge ι i L → (left i).HasCommonSection (right L)

variable [IsDomain R] [IsDiscreteValuationRing R]

theorem markedLines_force_characteristic
    {red : R →+* K} (hs : Function.Surjective red)
    {π : R} (hi : Irreducible π) (hπ : red π = 0) {n : ℕ} (hn : 0 < n)
    (h : D.MarkedLines η (truncRed red hπ hn)) :
    (p : Trunc π n) = 0 :=
  D.forces_characteristic_of_projectiveLineLifts η hs hi hπ hn h.left h.right h.crossing

theorem no_markedLines_after_index
    {red : R →+* K} (hs : Function.Surjective red)
    {π : R} (hi : Irreducible π) (hπ : red π = 0) {e : ℕ}
    (he : Associated (p : R) (π ^ e)) {n : ℕ} (hn : e < n) :
    IsEmpty (D.MarkedLines η (truncRed red hπ (Nat.zero_lt_of_lt hn))) :=
  ⟨fun h => hn.not_ge ((trunc_char_iff hi he n).mp
    (D.markedLines_force_characteristic η hs hi hπ _ h))⟩

end HartshorneC.Configuration

namespace HartshorneC

/-- Unconditional all-prime obstruction for the marked special-fibre lines
as closed subschemes, allowing arbitrary extensions of the residue field. -/
theorem exists_nonlifting_marked_lines (p : ℕ) (hp : p.Prime) :
    letI : Fact p.Prime := ⟨hp⟩
    let k := AlgebraicClosure (ZMod p)
    ∃ D : Configuration (ZMod.castHom (dvd_refl p) k),
      Pairwise (fun i j => (D.leftLine i).skew (D.leftLine j)) ∧
      Pairwise (fun i j => (D.rightLine i).skew (D.rightLine j)) ∧
      (∀ i L, (D.leftLine i).crosses (D.rightLine L) ↔
        Configuration.edge (ZMod.castHom (dvd_refl p) k) i L) ∧
      ∀ (K : Type) [Field K] (η : k →+* K)
        (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
        (red : R →+* K), Function.Surjective red →
        ∀ (π : R), Irreducible π → ∀ (hπ : red π = 0) (e : ℕ),
          Associated (p : R) (π ^ e) → ∀ (n : ℕ) (hn : e < n),
          IsEmpty (D.MarkedLines η (truncRed red hπ (Nat.zero_lt_of_lt hn))) := by
  let : Fact p.Prime := ⟨hp⟩
  let k := AlgebraicClosure (ZMod p)
  obtain ⟨D⟩ := exists_configuration (k := k) (p := p)
  exact ⟨D, D.left_skew, D.right_skew, D.crosses_iff_edge,
    fun _ _ η _ _ _ _ _ hs _ hi hπ _ he _ hn => D.no_markedLines_after_index η hs hi hπ he hn⟩

end HartshorneC

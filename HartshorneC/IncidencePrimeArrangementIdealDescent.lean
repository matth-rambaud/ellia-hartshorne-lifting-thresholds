module

public import HartshorneC.IncidencePrimeSurfaceIdealDescent
public import HartshorneC.FullCubicSurface

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Divisors Stacks.ProjectiveCohomology Stacks.BaseAdicFiltration

namespace HartshorneC.Full.LabelledSurface

variable {σ : Shape} {k K : Type} [Field k] [Field K] [Algebra k K]
variable [FiniteDimensional k K] [IsGalois k K] {d : ℕ}

/-- Descend both effective Cartier ideals of a split labelled surface
when the two families are separately Galois-stable. -/
theorem exists_cartierIdeals_of_galoisStable {D : Configuration σ K}
    {q : grading k d} {qK : grading K d} (F : LabelledSurface D qK)
    {g : projectiveHypersurface qK ⟶ projectiveHypersurface q}
    (h : IsPullback (projectiveHypersurfaceι qK) g
      (modRed (algebraMap k K)) (projectiveHypersurfaceι q))
    (leftPerm : Gal(K/k) → σ.Left ≃ σ.Left)
    (rightPerm : Gal(K/k) → σ.Right ≃ σ.Right)
    (leftMap : ∀ τ a, (D.leftLine a).map τ.toRingHom = D.leftLine (leftPerm τ a))
    (rightMap : ∀ τ b, (D.rightLine b).map τ.toRingHom = D.rightLine (rightPerm τ b)) :
    ∃ A B : (projectiveHypersurface q).IdealSheafData,
      IsEffectiveCartierDivisor A ∧ IsEffectiveCartierDivisor B ∧
      A.comap g = F.leftIdeal ∧ B.comap g = F.rightIdeal := by
  let _ (a : σ.Left) : IsClosedImmersion (F.line (.inl a)) := F.closed (.inl a)
  let _ (b : σ.Right) : IsClosedImmersion (F.line (.inr b)) := F.closed (.inr b)
  obtain ⟨A, hA, hAl⟩ := exists_primeSurfaceLineIdeal h D.leftLine
    (fun a => D.pivot (.inl a)) leftPerm leftMap (fun a => F.line (.inl a))
    (fun a => F.hom (.inl a)) F.leftDisjoint F.leftIdeal_cartier
  obtain ⟨B, hB, hBl⟩ := exists_primeSurfaceLineIdeal h D.rightLine
    (fun b => D.pivot (.inr b)) rightPerm rightMap (fun b => F.line (.inr b))
    (fun b => F.hom (.inr b)) F.rightDisjoint F.rightIdeal_cartier
  exact ⟨A, B, hA, hB, hAl, hBl⟩

end HartshorneC.Full.LabelledSurface

namespace HartshorneC.PrimePlane

variable {p d : ℕ} [Fact p.Prime]

/-- The two complete cubic-field line unions on the base-changed surface
are the pullbacks of effective Cartier ideals over the prime field. -/
theorem exists_descendedArrangementIdeals (q : grading (ZMod p) d)
    (F : Full.LabelledSurface (Full.cubicConfiguration p)
      (GradedRingHom.gradedAddHom (polyRed (primeMap p)) d q)) :
    let qK := GradedRingHom.gradedAddHom (polyRed (primeMap p)) d q
    ∃ g : projectiveHypersurface qK ⟶ projectiveHypersurface q,
      IsPullback (projectiveHypersurfaceι qK) g (modRed (primeMap p)) (projectiveHypersurfaceι q) ∧
      ∃ A B : (projectiveHypersurface q).IdealSheafData,
        IsEffectiveCartierDivisor A ∧ IsEffectiveCartierDivisor B ∧
        A.comap g = F.leftIdeal ∧ B.comap g = F.rightIdeal := by
  obtain ⟨g, hg⟩ := projectiveHypersurface_pullback (primeMap p) q
  have _ : FiniteDimensional (ZMod p) (CubicField p) := Module.Finite.of_finite
  let leftPerm (τ : Gal(CubicField p/ZMod p)) : (Full.cubicShape p).Left ≃ (Full.cubicShape p).Left :=
    Equiv.optionCongr (NormOne.equiv τ.toRingEquiv)
  let rightPerm (τ : Gal(CubicField p/ZMod p)) : (Full.cubicShape p).Right ≃
      (Full.cubicShape p).Right :=
    Equiv.sumCongr (Equiv.refl Bool) (NormOne.equiv τ.toRingEquiv)
  exact ⟨g, hg, F.exists_cartierIdeals_of_galoisStable hg leftPerm rightPerm
    (fun τ a => line_map_equiv τ.toRingEquiv (.inl a))
    (fun τ b => line_map_equiv τ.toRingEquiv (.inr b))⟩

/-- A smooth prime-field surface above the given degree bound, carrying
effective Cartier divisors that split into the two complete line families
over the cubic field. -/
theorem exists_cubic_labelledSurface_with_descendedIdeals (p : ℕ) [Fact p.Prime] (N : ℕ) :
    ∃ (d : ℕ) (q : grading (ZMod p) d),
      let a := GradedRingHom.gradedAddHom (polyRed (primeMap p)) d q
      N ≤ d ∧ (q : Poly (ZMod p)) ≠ 0 ∧ SmoothOfRelativeDimension 2 (surfaceMap q) ∧
      ∃ (g : projectiveHypersurface a ⟶ projectiveHypersurface q)
        (F : Full.LabelledSurface (Full.cubicConfiguration p) a)
        (A B : (projectiveHypersurface q).IdealSheafData),
        IsPullback g (projectiveHypersurfaceι a) (projectiveHypersurfaceι q) (modRed (primeMap p)) ∧
        IsEffectiveCartierDivisor A ∧ IsEffectiveCartierDivisor B ∧
        A.comap g = F.leftIdeal ∧ B.comap g = F.rightIdeal := by
  obtain ⟨d, q, hd, hq, hs, _, ⟨F⟩⟩ := Full.exists_cubic_labelledSurface p N
  obtain ⟨g, hg, A, B, hA, hB, hAl, hBl⟩ := exists_descendedArrangementIdeals q F
  exact ⟨d, q, hd, hq, hs, g, F, A, B, hg.flip, hA, hB, hAl, hBl⟩

end HartshorneC.PrimePlane

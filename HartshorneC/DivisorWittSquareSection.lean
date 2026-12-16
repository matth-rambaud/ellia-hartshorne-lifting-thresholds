module

public import HartshorneC.DivisorWittDividedCech
public import HartshorneC.DivisorWittEtaleNormal

/-! Local lifts of the four coordinate sections by square decomposition. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace HartshorneC.WittCurve

universe u

variable {X Y : Scheme.{u}} {i : X ⟶ Y} {L : X.Modules} {M : Y.Modules}

/-- Reduction of a section written in a lifted frame reduces its
coefficient and the frame separately. -/
theorem fiberSection_smul (red : M ⟶ (Scheme.Modules.pushforward i).obj L)
    (U : Y.Opens) (a : Γ(Y, U)) (s : Γ(M, U)) :
    fiberSection red U (a • s) = (i.app U a) • fiberSection red U s :=
  Scheme.Modules.Hom.app_smul red a s

variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2]
  {p : Y ⟶ Spec (.of (TruncatedWittVector 2 2 k))} [Flat p] {p₀ : X ⟶ Spec (.of k)}

variable (U : Y.Opens)


/-- Over an affine étale parameter chart of the special fibre, square
decomposition supplies simultaneous lifts of the four coordinates in any
lifted frame. The square-root and parameter lifts are shared by all
differential-valued tests. -/
theorem exists_square_section_lifts
    (hp : IsPullback i p₀ p (Spec.map (CommRingCat.ofHom (wittTwoReduction k))))
    (hU : IsAffineOpen U) (red : M ⟶ (Scheme.Modules.pushforward i).obj L) (ℓ : Γ(M, U))
    [IsDomain Γ(X, i ⁻¹ᵁ U)] [IsIntegrallyClosed Γ(X, i ⁻¹ᵁ U)]
    [Algebra k Γ(X, i ⁻¹ᵁ U)] [Algebra (Polynomial k) Γ(X, i ⁻¹ᵁ U)] [IsScalarTower k (Polynomial k) Γ(X, i ⁻¹ᵁ U)]
    [Algebra.Etale (Polynomial k) Γ(X, i ⁻¹ᵁ U)]
    (f : Fin 4 → Γ(X, i ⁻¹ᵁ U)) :
    ∃ (z : Γ(Y, U)) (a b : Fin 4 → Γ(Y, U)),
      i.app U z = algebraMap (Polynomial k) Γ(X, i ⁻¹ᵁ U) Polynomial.X ∧
        ∀ j, f j = (i.app U (a j)) ^ 2 + i.app U z * (i.app U (b j)) ^ 2 ∧
          fiberSection red U ((a j ^ 2 + z * b j ^ 2) • ℓ) = f j • fiberSection red U ℓ := by
  let t := algebraMap (Polynomial k) Γ(X, i ⁻¹ᵁ U) Polynomial.X
  have hr := (exact_reduction_on_affine_witt_fibre hp U hU).2
  obtain ⟨z, hz⟩ := hr t
  choose a₀ b₀ hab using fun j => square_decomposition_of_etale_normal (k := k) (f j)
  choose a ha using fun j => hr (a₀ j)
  choose b hb using fun j => hr (b₀ j)
  refine ⟨z, a, b, hz, fun j => ⟨?_, ?_⟩⟩
  · rw [hz, ha, hb]
    exact hab j
  · rw [fiberSection_smul]
    have he : i.app U (a j ^ 2 + z * b j ^ 2) = f j := by
      change (i.app U).hom (a j ^ 2 + z * b j ^ 2) = f j
      rw [map_add, map_mul, map_pow, map_pow]
      exact ((hab j).trans (by rw [ha, hb, hz])).symm
    rw [he]

#print axioms exists_square_section_lifts

end HartshorneC.WittCurve

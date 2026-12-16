module

public import HartshorneC.DivisorWittOverlapData

/-! Recover the auxiliary overlap witnesses from the lifted parameter
sections and the reduced local chart primitives. -/

@[expose] public noncomputable section

open CategoryTheory

namespace HartshorneC.WittCurve

universe u

variable {R : Type u} [CommRing R] [CharP R 2] [IsReduced R]

/-- Supply the local chart data in the two original frames, with actual
lifted coordinates. The frame square roots, their lifts, both inverses, and
the transformation of the derivative are obtained on the overlap. -/
theorem exists_overlapData_of_lifted_coordinates {B : CommRingCat.{u}} (red : B →+* R)
    (hred : ExactReductionByTwo red) (hsurj : Function.Surjective red)
    (D DZ : R →+ R)
    (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    (hDZ : ∀ x y, DZ (x * y) = DZ x * y + x * DZ y)
    (hDD : ∀ x, D (D x) = 0)
    (hconstants : ∀ x, D x = 0 → ∃ y, x = y ^ 2)
    (lam z Z : B) (hunit : IsUnit (red lam)) (hz : D (red z) = 1) (hZ : DZ (red Z) = 1)
    (a b ap bp divided : Fin 4 → B) (f g fZ gZ : Fin 4 → R)
    (hframe_f : ∀ i, f i = red lam * fZ i)
    (hframe_g : ∀ i, gZ i = (red lam * DZ (red z)) * g i)
    (hf : ∀ i, f i = red (a i) ^ 2 + red z * red (b i) ^ 2)
    (hfZ : ∀ i, fZ i = red (ap i) ^ 2 + red Z * red (bp i) ^ 2)
    (hfg : dot f g = 0) (hdfg : dot (dRow D f) g = 0)
    (ρ ρZ Az AZ : R)
    (hmin : ComplementaryMinors f (dRow D f) g (dRow D g) ρ)
    (hminZ : ComplementaryMinors fZ (dRow DZ fZ) gZ (dRow DZ gZ) ρZ)
    (hprim : quadratic f g ρ = Az ^ 2 + red z * rootContraction g (red ∘ a) (red ∘ b) ^ 2)
    (hprimZ : quadratic fZ gZ ρZ = AZ ^ 2 + red Z * rootContraction gZ (red ∘ ap) (red ∘ bp) ^ 2)
    (i j : Fin 4) (hij : i ≠ j) (hu : IsUnit (minor f (dRow D f) i j))
    (hdiv : ∀ i, ((a i) ^ 2 + z * (b i) ^ 2) - lam * ((ap i) ^ 2 + Z * (bp i) ^ 2) =
      2 * divided i) :
    ∃ W : OverlapData R (D (red Z)) Az AZ, W.liftRing = B ∧ W.g = g ∧
      W.reduce ∘ W.divided = red ∘ divided := by
  obtain ⟨lamInv, hLam⟩ := isUnit_iff_exists_inv.mp hunit
  have hex (r : R) : ∃ c d : R, r = c ^ 2 + red z * d ^ 2 := by
    obtain ⟨⟨c, d⟩, h, _⟩ := existsUnique_square_decomposition D hD hDD hconstants (red z) r hz
    exact ⟨c, d, h⟩
  obtain ⟨hJac, hchange⟩ := parameter_derivative_change D DZ hD hDZ (red z) (red Z) hz hZ hex
  obtain ⟨c₀, d₀, hcd⟩ := hex (red lam)
  obtain ⟨e₀, u₀, heu⟩ := hex (red lam * red Z)
  obtain ⟨c, hc⟩ := hsurj c₀
  obtain ⟨d, hd⟩ := hsurj d₀
  obtain ⟨e, he⟩ := hsurj e₀
  obtain ⟨u, hU⟩ := hsurj u₀
  have hscale_f : scaleRow lamInv f = fZ := by
    funext l
    rw [scaleRow, hframe_f, ← mul_assoc, mul_comm lamInv, hLam, one_mul]
  have hscale_g : scaleRow (red lam * DZ (red z)) g = gZ :=
    funext fun l => (hframe_g l).symm
  let W : OverlapData R (D (red Z)) Az AZ :=
    { liftRing := B
      reduce := red
      exactReduction := hred
      lam := lam
      z := z
      Z := Z
      c := c
      d := d
      e := e
      u := u
      a := a
      b := b
      ap := ap
      bp := bp
      divided := divided
      f := f
      g := g
      D := D
      DZ := DZ
      leibniz := hD
      lamInv := lamInv
      jacInv := DZ (red z)
      ρ := ρ
      ρZ := ρZ
      hZ := rootContraction gZ (red ∘ ap) (red ∘ bp)
      parameter_normalized := hz
      frame_inverse := hLam
      jacobian_eq := rfl
      jacobian_inverse := hJac
      derivative_change := hchange
      frame_decomposition := by rwa [hc, hd]
      frame_parameter_decomposition := by rwa [he, hU]
      left_decomposition := hf
      right_decomposition := by simpa only [hscale_f] using hfZ
      euler_annihilator := hfg
      tangent_annihilator := hdfg
      left_minors := hmin
      right_minors := by simpa only [hscale_f, hscale_g] using hminZ
      left_primitive := hprim
      right_primitive := by simpa only [hscale_f, hscale_g] using hprimZ
      i := i
      j := j
      pivot_distinct := hij
      unit_pivot := hu
      actual_difference := hdiv }
  exact ⟨W, rfl, rfl, rfl⟩

#print axioms exists_overlapData_of_lifted_coordinates

end HartshorneC.WittCurve

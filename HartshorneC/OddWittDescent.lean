module

public import HartshorneC.OddGraphWitt
public import HartshorneC.BaseChange

/-! Testing a prime-field embedded lift after extension to Witt vectors. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HartshorneC.IncidenceLegendre

namespace HartshorneC.OddSplit

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]

local notation "W₂" => TruncatedWittVector p 2 k
local notation "red" => OddLegendre.wittReduction p k

theorem witt_ker_square : RingHom.ker red ^ 2 = ⊥ := by
  have he : RingHom.ker red = Ideal.span {(p : W₂)} := by
    ext z
    rw [RingHom.mem_ker, (OddLegendre.exactPrimeReduction_witt p k).kernel_eq_multiples,
      Ideal.mem_span_singleton]
    rfl
  rw [he, Ideal.span_singleton_pow, sq_eq_zero_of_wittReduction_eq_zero p k
    (by rw [map_natCast, CharP.cast_eq_zero k p]), Ideal.span_singleton_zero]

/-- Any geometric model of the base change can serve as a test. Neither
a choice of equations nor a particular presentation of the pullback is needed. -/
theorem no_zmod_square_of_witt_obstruction
    {C T : Scheme} (i : C ⟶ P3 (.of (ZMod p))) (j : T ⟶ P3 (.of k))
    (φ : ZMod p →+* k) (v : T ⟶ C)
    (hc : IsPullback v j i (ambientMap (CommRingCat.ofHom φ)))
    (hn : ¬ HasFlatEmbeddedLift j (CommRingCat.ofHom red)) :
    ∀ q : ZMod (p ^ 2) →+* ZMod p, ¬ HasFlatEmbeddedLift i (CommRingCat.ofHom q) := by
  intro q h
  have hzero : (↑(p ^ 2 : ℕ) : W₂) = 0 := by
    rw [Nat.cast_pow]
    exact sq_eq_zero_of_wittReduction_eq_zero p k
      (by rw [map_natCast, CharP.cast_eq_zero k p])
  let a := ZMod.castHom (ringChar.dvd hzero) W₂
  have he : CommRingCat.ofHom q ≫ CommRingCat.ofHom φ =
      CommRingCat.ofHom a ≫ CommRingCat.ofHom red := by
    rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg CommRingCat.ofHom (Subsingleton.elim _ _)
  obtain ⟨X, J, u, hJ, hflat, hcart⟩ := h
  have hbig := hc.paste_horiz hcart
  rw [← ambientMap_comp, he, ambientMap_comp] at hbig
  exact hn (exists_flat_embedded_baseChange J (ambientMap (CommRingCat.ofHom a)) _ _ _
    (ambientMap_cartesian (CommRingCat.ofHom a)) (ambientMap (CommRingCat.ofHom red)) _ _ hbig)

#print axioms witt_ker_square
#print axioms no_zmod_square_of_witt_obstruction

end HartshorneC.OddSplit

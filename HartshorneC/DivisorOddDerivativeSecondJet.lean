module

public import HartshorneC.DivisorOddDerivativeJet

@[expose] public noncomputable section

namespace HartshorneC

/-- Approximating functions modulo the square of an ideal gives approximation
modulo its cube by quadratic products. The presence of one lets the products
include every linear term. -/
theorem exists_approx_mod_cube_of_products
    {A : Type*} [CommRing A] (m : Ideal A) (P Q : AddSubgroup A)
    (h1 : 1 ∈ P) (hprod : ∀ a ∈ P, ∀ b ∈ P, a * b ∈ Q)
    (hP : ∀ a : A, ∃ b ∈ P, b - a ∈ m ^ 2) :
    ∀ a : A, ∃ b ∈ Q, b - a ∈ m ^ 3 := by
  have hlin : P ≤ Q := fun a ha => by simpa only [mul_one] using hprod a ha 1 h1
  have hm2 : m ^ 2 ≤ m := Ideal.pow_le_self (by decide : (2 : ℕ) ≠ 0)
  have hcor : ∀ z ∈ m ^ 2, ∃ b ∈ Q, b - z ∈ m ^ 3 := by
    intro z hz
    rw [pow_two] at hz
    refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · obtain ⟨a', ha', haa⟩ := hP a
      obtain ⟨b', hb', hbb⟩ := hP b
      have hb₁ : b' ∈ m := by
        have hh := Ideal.add_mem m (hm2 hbb) hb
        rwa [sub_add_cancel] at hh
      refine ⟨a' * b', hprod a' ha' b' hb', ?_⟩
      have hA : (a' - a) * b' ∈ m ^ 3 := by
        rw [show m ^ 3 = m ^ 2 * m from pow_succ m 2]
        exact Ideal.mul_mem_mul haa hb₁
      have hB : a * (b' - b) ∈ m ^ 3 := by
        rw [mul_comm a, show m ^ 3 = m ^ 2 * m from pow_succ m 2]
        exact Ideal.mul_mem_mul hbb ha
      have h := (m ^ 3).add_mem hA hB
      convert h using 1
      ring
    · obtain ⟨x', hx', hxx⟩ := hx
      obtain ⟨y', hy', hyy⟩ := hy
      refine ⟨x' + y', Q.add_mem hx' hy', ?_⟩
      have h := (m ^ 3).add_mem hxx hyy
      convert h using 1
      ring
  intro a
  obtain ⟨r, hr, hra⟩ := hP a
  obtain ⟨s, hs, hsa⟩ := hcor (a - r) (by simpa only [neg_sub] using (m ^ 2).neg_mem hra)
  refine ⟨r + s, Q.add_mem (hlin hr) hs, ?_⟩
  convert hsa using 1
  ring

#print axioms exists_approx_mod_cube_of_products

end HartshorneC

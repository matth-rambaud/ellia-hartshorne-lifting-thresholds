module

public import HartshorneC.PinchOddDescentFrobenius
public import Mathlib.FieldTheory.Finite.Extension

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

namespace HartshorneC.OddSplit

private theorem mem_range_of_pow_card_eq
    {F K k : Type} [Field F] [Field K] [Fintype K] [Field k] [Algebra F K] [Algebra F k]
    (e : K →ₐ[F] k) (x : k) (hx : x ^ Fintype.card K = x) : x ∈ Set.range e := by
  classical
  by_contra hn
  let S := Finset.univ.image e
  have hc : S.card = Fintype.card K := by
    exact (Finset.card_image_of_injective _ (show Function.Injective (⇑e) from e.injective)).trans Finset.card_univ
  have hxS : x ∉ S := fun h => hn (by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨y, rfl⟩)
  let P : k[X] := Polynomial.X ^ Fintype.card K - Polynomial.X
  have hcard : 1 < Fintype.card K := Fintype.one_lt_card
  have hne : P ≠ 0 := by
    intro hp
    have he : (Polynomial.X : k[X]) ^ Fintype.card K = Polynomial.X := sub_eq_zero.mp hp
    have hd := congrArg natDegree he
    simp only [natDegree_X_pow, natDegree_X] at hd
    omega
  have hr : ∀ y ∈ insert x S, y ∈ P.roots := by
    intro y hy
    refine (mem_roots hne).2 ?_
    have he : y ^ Fintype.card K = y := by
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
        rw [← map_pow, FiniteField.pow_card]
    simp [P, IsRoot, he]
  have hbound := card_le_degree_of_subset_roots (p := P) (Z := insert x S) hr
  rw [Finset.card_insert_of_notMem hxS, hc] at hbound
  have hdeg := natDegree_sub_le ((Polynomial.X : k[X]) ^ Fintype.card K) Polynomial.X
  rw [natDegree_X_pow, natDegree_X, max_eq_left hcard.le] at hdeg
  exact Nat.not_succ_le_self _ (hbound.trans hdeg)

/-- A finite subextension of degree exactly `N` contains both the given
finite field and all coefficients fixed by the `N`-th Frobenius power. -/
theorem exists_extension_of_degree_with_coefficients
    (p : ℕ) [Fact p.Prime] (K k : Type) [Field K] [Finite K] [Field k]
    [CharP k p] [IsAlgClosed k] [Algebra (ZMod p) K] [Algebra (ZMod p) k]
    (ι : K →ₐ[ZMod p] k) (N : ℕ) (hN : 0 < N) (hd : Module.finrank (ZMod p) K ∣ N)
    (x : Fin 4 → k) (hx : ∀ a, x a ^ (p ^ N) = x a) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra (ZMod p) L)
      (j : K →ₐ[ZMod p] L) (η : L →ₐ[ZMod p] k) (y : Fin 4 → L),
      η.comp j = ι ∧ Module.finrank (ZMod p) L = N ∧ ∀ a, η (y a) = x a := by
  classical
  obtain ⟨n, hn⟩ := hd
  have : NeZero n := ⟨fun h => by simp [h] at hn; omega⟩
  have : CharP K p := charP_of_injective_ringHom (algebraMap (ZMod p) K).injective p
  let L := FiniteField.Extension K p n
  let : Algebra K k := ι.toRingHom.toAlgebra
  have : IsScalarTower (ZMod p) K k := .of_algebraMap_eq' (by
    apply RingHom.ext
    intro z
    exact (ι.commutes z).symm)
  let ηK : L →ₐ[K] k := IsAlgClosed.lift
  let η := ηK.restrictScalars (ZMod p)
  let j := IsScalarTower.toAlgHom (ZMod p) K L
  have hcomp : η.comp j = ι := AlgHom.ext fun z => ηK.commutes z
  have hdeg : Module.finrank (ZMod p) L = N :=
    (FiniteField.finrank_zmod_extension K p n).trans hn.symm
  let : Fintype L := Fintype.ofFinite L
  have hcl : Fintype.card L = p ^ N := by
    rw [Fintype.card_eq_nat_card, ← hdeg, ← FiniteField.pow_finrank_eq_natCard p]
  have hroot (a : Fin 4) : x a ∈ Set.range η := mem_range_of_pow_card_eq η _ (hcl.symm ▸ hx a)
  choose y hy using hroot
  exact ⟨L, inferInstance, inferInstance, inferInstance, j, η, y, hcomp, hdeg, hy⟩

#print axioms exists_extension_of_degree_with_coefficients

end HartshorneC.OddSplit

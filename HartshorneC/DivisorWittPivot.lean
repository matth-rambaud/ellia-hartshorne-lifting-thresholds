module

public import HartshorneC.DivisorWittParameter
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace HartshorneC.WittCurve

open scoped BigOperators

variable {R : Type*} [CommRing R]

/-- The dot product is independent of the order of the four coordinates. -/
theorem dot_reindex (f g : Fin 4 → R) (σ : Equiv.Perm (Fin 4)) :
    dot (f ∘ σ) (g ∘ σ) = dot f g := by
  have hsum (u v : Fin 4 → R) : dot u v = ∑ i, u i * v i := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change dot u v = u 0 * v 0 + (u 1 * v 1 + (u 2 * v 2 + u 3 * v 3))
    unfold dot
    ring
  rw [hsum, hsum]
  exact Equiv.sum_comp σ (fun i => f i * g i)

variable [CharP R 2]

private theorem minor_swap (f g : Fin 4 → R) (i j : Fin 4) :
    minor f g i j = minor f g j i := by
  simp only [minor, sub_eq_add_of_charTwo]
  exact add_comm _ _

private theorem minor_ordered (f g : Fin 4 → R) (i j : Fin 4) :
    minor f g i j = minor f g (min i j) (max i j) := by
  rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, minor_swap]

/-- In characteristic two, the six complementary identities give the
relation in any four distinct columns. -/
theorem ComplementaryMinors.apply_distinct {f df g dg : Fin 4 → R} {ρ : R}
    (hc : ComplementaryMinors f df g dg ρ) (i j k l : Fin 4) (h : [i, j, k, l].Nodup) :
    minor g dg i j = ρ * minor f df k l := by
  have h02 := hc.minor02.trans (neg_eq_self_of_charTwo _)
  have h13 := hc.minor13.trans (neg_eq_self_of_charTwo _)
  rw [minor_ordered g dg i j, minor_ordered f df k l]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l
  all_goals try (exact False.elim (of_decide_eq_false rfl h))
  all_goals
    first
    | exact hc.minor01
    | exact h02
    | exact hc.minor03
    | exact hc.minor12
    | exact h13
    | exact hc.minor23

/-- The local complementary scalar is unaffected by simultaneously
permuting the four coordinates. -/
theorem ComplementaryMinors.reindex {f df g dg : Fin 4 → R} {ρ : R}
    (hc : ComplementaryMinors f df g dg ρ) (σ : Equiv.Perm (Fin 4)) :
    ComplementaryMinors (f ∘ σ) (df ∘ σ) (g ∘ σ) (dg ∘ σ) ρ := by
  have hp (i j k l : Fin 4) (hn : [i, j, k, l].Nodup) :
      minor (g ∘ σ) (dg ∘ σ) i j = ρ * minor (f ∘ σ) (df ∘ σ) k l := by
    have ht : [σ i, σ j, σ k, σ l].Nodup := by
      simpa only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        σ.injective.eq_iff] using hn
    exact hc.apply_distinct _ _ _ _ ht
  exact ⟨hp 0 1 2 3 (by decide),
    by simpa only [neg_eq_self_of_charTwo] using hp 0 2 1 3 (by decide),
    hp 0 3 1 2 (by decide), hp 1 2 0 3 (by decide),
    by simpa only [neg_eq_self_of_charTwo] using hp 1 3 0 2 (by decide),
    hp 2 3 0 1 (by decide)⟩

/-- A unit pivot in any two columns suffices, without relabeling the
four fixed projective coordinates in the output. -/
theorem existsUnique_complementaryMinors_of_pivot (f df g dg : Fin 4 → R)
    (hfg : dot f g = 0) (hdfg : dot df g = 0)
    (hfdg : dot f dg = 0) (hdfdg : dot df dg = 0)
    (σ : Equiv.Perm (Fin 4)) (hu : IsUnit (minor f df (σ 0) (σ 1))) :
    ∃! ρ, ComplementaryMinors f df g dg ρ := by
  obtain ⟨ρ, hc, huniq⟩ := existsUnique_complementaryMinors (f ∘ σ) (df ∘ σ)
    (g ∘ σ) (dg ∘ σ) (by rwa [dot_reindex]) (by rwa [dot_reindex])
    (by rwa [dot_reindex]) (by rwa [dot_reindex]) hu
  have hinv (u : Fin 4 → R) : (u ∘ σ) ∘ σ.symm = u := by
    funext i
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  refine ⟨ρ, ?_, ?_⟩
  · simpa only [hinv] using hc.reindex σ.symm
  · intro r hr
    exact huniq r (hr.reindex σ)

/-- Any two distinct indices can be made the first two columns. -/
theorem exists_permutation_of_pair (i j : Fin 4) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
  let a := Equiv.swap (0 : Fin 4) i
  have ha0 : a 0 = i := Equiv.swap_apply_left 0 i
  have ha1 : a 1 ≠ i := by
    intro h
    exact (by decide : (1 : Fin 4) ≠ 0) (a.injective (h.trans ha0.symm))
  refine ⟨a.trans (Equiv.swap (a 1) j), ?_, ?_⟩
  · change Equiv.swap (a 1) j (a 0) = i
    rw [ha0, Equiv.swap_apply_of_ne_of_ne ha1.symm hij]
  · exact Equiv.swap_apply_left (a 1) j

/-- Complementary scalars agree whenever one of the source minors is a unit. -/
theorem ComplementaryMinors.scalar_eq_of_unit_pair {f df g dg : Fin 4 → R} {ρ τ : R}
    (hρ : ComplementaryMinors f df g dg ρ) (hτ : ComplementaryMinors f df g dg τ)
    (i j : Fin 4) (hij : i ≠ j) (hu : IsUnit (minor f df i j)) : ρ = τ := by
  obtain ⟨σ, hi, hj⟩ := exists_permutation_of_pair i j hij
  have h := (hρ.reindex σ).minor23.symm.trans (hτ.reindex σ).minor23
  change ρ * minor f df (σ 0) (σ 1) = τ * minor f df (σ 0) (σ 1) at h
  rw [hi, hj] at h
  obtain ⟨inv, hinv⟩ := isUnit_iff_exists_inv.mp hu
  simpa only [mul_assoc, hinv, mul_one] using congrArg (fun r => r * inv) h

/-- The locally calculated quadratic coefficients agree under the actual
parameter and frame transition, even if they used different unit pivots. -/
theorem quadratic_transition_of_complementary (D DZ : R →+ R)
    (leibniz : ∀ x y, D (x * y) = D x * y + x * D y)
    (lam lamInv jac jacInv ρ ρZ : R) (hLam : lam * lamInv = 1) (hJac : jac * jacInv = 1)
    (hD : ∀ r, DZ r = jacInv * D r) (f g : Fin 4 → R)
    (hc : ComplementaryMinors f (dRow D f) g (dRow D g) ρ)
    (hcZ : ComplementaryMinors (scaleRow lamInv f) (dRow DZ (scaleRow lamInv f))
      (scaleRow (lam * jacInv) g) (dRow DZ (scaleRow (lam * jacInv) g)) ρZ)
    (i j : Fin 4) (hij : i ≠ j) (hu : IsUnit (minor f (dRow D f) i j)) :
    quadratic f g ρ = jac ^ 2 * quadratic (scaleRow lamInv f) (scaleRow (lam * jacInv) g) ρZ := by
  have hLamInv : IsUnit lamInv := isUnit_iff_exists_inv.mpr ⟨lam, by rw [mul_comm, hLam]⟩
  have hJacInv : IsUnit jacInv := isUnit_iff_exists_inv.mpr ⟨jac, by rw [mul_comm, hJac]⟩
  have huZ : IsUnit (minor (scaleRow lamInv f) (dRow DZ (scaleRow lamInv f)) i j) := by
    rw [minor_scale_and_change_derivative D DZ leibniz jacInv lamInv hD]
    exact ((hLamInv.pow 2).mul hJacInv).mul hu
  have hρ := hcZ.scalar_eq_of_unit_pair
    (complementaryMinors_change D DZ leibniz lam lamInv jacInv ρ hLam hD f g hc) i j hij huZ
  rw [hρ, quadratic_scale lam lamInv jacInv ρ hLam]
  calc
    _ = (jac * jacInv) ^ 2 * quadratic f g ρ := by rw [hJac, one_pow, one_mul]
    _ = _ := by ring

/-- The local scalar and the differentiated quadratic coefficient on any
unit-minor chart, with the original coordinate order throughout the result. -/
theorem exists_quadratic_derivative_of_unit_pair (D : R →+ R)
    (leibniz : ∀ x y, D (x * y) = D x * y + x * D y)
    (squareZero : ∀ r, D (D r) = 0)
    (z : R) (f g a b : Fin 4 → R) (hz : D z = 1)
    (hf : ∀ i, f i = a i ^ 2 + z * b i ^ 2)
    (hfg : dot f g = 0) (hdfg : dot (dRow D f) g = 0)
    (i j : Fin 4) (hij : i ≠ j) (hu : IsUnit (minor f (dRow D f) i j)) :
    ∃ ρ, ComplementaryMinors f (dRow D f) g (dRow D g) ρ ∧
      D (quadratic f g ρ) = rootContraction g a b ^ 2 := by
  obtain ⟨σ, hi, hj⟩ := exists_permutation_of_pair i j hij
  have hup : IsUnit (minor f (dRow D f) (σ 0) (σ 1)) := by rwa [hi, hj]
  obtain ⟨hdg, hddg⟩ := dot_derivative_annihilators D leibniz squareZero f g hfg hdfg
  obtain ⟨ρ, hc, _⟩ := existsUnique_complementaryMinors_of_pivot f (dRow D f) g (dRow D g)
    hfg hdfg hdg hddg σ hup
  have hρ := map_complementaryScalar_zero D leibniz squareZero (f ∘ σ) (g ∘ σ) ρ
    (hc.reindex σ) hup
  exact ⟨ρ, hc, quadratic_derivative_of_scalar_closed D leibniz z ρ f g a b hz hf hfg hdfg hc hρ⟩

#print axioms existsUnique_complementaryMinors_of_pivot
#print axioms exists_quadratic_derivative_of_unit_pair
#print axioms quadratic_transition_of_complementary

end HartshorneC.WittCurve

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public noncomputable section

namespace HartshorneC

/-- The Chinese remainder theorem for a finite collection of distinct
rational evaluations. -/
theorem surjective_pi_ringHom_of_distinct_kernels
    {R k ι : Type*} [CommRing R] [Field k] [Fintype ι]
    (res : ι → R →+* k) (hres : ∀ i, Function.Surjective (res i))
    (hker : Function.Injective fun i => RingHom.ker (res i)) :
    Function.Surjective (fun r i => res i r) := by
  have hcop : Pairwise (Function.onFun IsCoprime fun i => RingHom.ker (res i)) :=
    fun i j hne => Ideal.isCoprime_iff_sup_eq.mpr
      ((RingHom.ker_isMaximal_of_surjective (res i) (hres i)).coprime_of_ne
        (RingHom.ker_isMaximal_of_surjective (res j) (hres j)) (fun e => hne (hker e)))
  intro t
  choose x hx using fun i => hres i (t i)
  obtain ⟨r, hr⟩ := Ideal.exists_forall_sub_mem_ideal hcop x
  refine ⟨r, funext fun i => ?_⟩
  have h := RingHom.mem_ker.mp (hr i)
  rw [map_sub, sub_eq_zero] at h
  exact h.trans (hx i)

/-- Over an affine scheme distinct rational evaluations can prescribe their
values simultaneously as soon as each coordinate is separately attainable.
The scalar rings may be nonreduced. -/
theorem surjective_nodeValues_of_distinct_kernels
    {R k E ι : Type*} [CommRing R] [Field k] [AddCommGroup E] [SMul R E] [Fintype ι]
    (res : ι → R →+* k) (eval : ι → E →+ k)
    (hres : ∀ i, Function.Surjective (res i))
    (hker : Function.Injective fun i => RingHom.ker (res i))
    (heval : ∀ i, Function.Surjective (eval i))
    (hsmul : ∀ i r x, eval i (r • x) = res i r * eval i x) :
    Function.Surjective (fun x i => eval i x) := by
  classical
  intro t
  choose x hx using fun i => heval i (t i)
  have hsep (i : ι) : ∃ r : R, ∀ j : ι, res j r = if j = i then 1 else 0 := by
    obtain ⟨r, hr⟩ := surjective_pi_ringHom_of_distinct_kernels res hres hker
      (fun j => if j = i then 1 else 0)
    exact ⟨r, fun j => congrFun hr j⟩
  choose r hr using hsep
  refine ⟨∑ i, r i • x i, funext fun j => ?_⟩
  simp only [map_sum, hsmul, hr, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single j]
  · simpa using hx j
  · intro i _ hne
    simp [Ne.symm hne]
  · simp

end HartshorneC

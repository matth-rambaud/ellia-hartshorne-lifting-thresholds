module

public import HartshorneC.Specialization
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The consequences of finding the counterexample over the prime field. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HartshorneC

/-- Nonliftability survives extending the ground field. A lift after two
successive field extensions would lift the base change along their composite. -/
theorem NoCharZeroLift.baseExtend
    {k K : Type} [Field k] [Field K] {C : Scheme} {i : C ⟶ P3 (.of k)}
    (h : NoCharZeroLift i) (f : k →+* K) :
    NoCharZeroLift (extended i (CommRingCat.ofHom f)) := by
  intro L _ g R _ _ _ _ red hred hlift
  let a := ambientMap (CommRingCat.ofHom f)
  let b := ambientMap (CommRingCat.ofHom g)
  have hcomp := (IsPullback.of_hasPullback (pullback.snd i a) b).paste_horiz
    (IsPullback.of_hasPullback i a)
  dsimp only [a, b] at hcomp
  rw [← ambientMap_comp, ← CommRingCat.ofHom_comp] at hcomp
  obtain ⟨X, j, u, hj, hflat, hcart⟩ := hlift
  apply h L (g.comp f) R red hred
  refine ⟨X, j, hcomp.isoPullback.inv ≫ u, hj, hflat, ?_⟩
  apply hcart.of_iso' hcomp.isoPullback.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp
  · simpa only [Iso.symm_hom, Iso.refl_hom, Category.comp_id] using hcomp.isoPullback_inv_snd
  · simp
  · simp

/-- Base change of a bad curve along a field homomorphism gives a bad
curve over the target field. -/
theorem HasBadCurve.baseExtend {k K : Type} [Field k] [Field K]
    (h : HasBadCurve k) (f : k →+* K) : HasBadCurve K := by
  obtain ⟨C, i, _, hi, hs, hg, hno⟩ := h
  let f' := CommRingCat.ofHom f
  have hbase := ambientMap_cartesian f'
  have hg' : GeometricallyIntegral (extended i f' ≫ structureMap (.of K)) :=
    embedded_pullback_property (@GeometricallyIntegral) i _ _ _ _ hbase hg
  obtain ⟨x, _⟩ := (extended i f' ≫ structureMap (.of K)).surjective
    (Nonempty.some (inferInstance : Nonempty (Spec (.of K))))
  exact ⟨_, extended i f', ⟨x⟩, inferInstance,
    embedded_pullback_property (@SmoothOfRelativeDimension 1) i _ _ _ _ hbase hs,
    hg', hno.baseExtend f⟩

/-- The prime-field existence claim, for every prime. -/
def PrimeFieldConjectureC : Prop :=
  ∀ (p : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩; HasBadCurve (ZMod p)

/-- A prime-field witness in characteristic `p` gives a witness over every
field of that characteristic. -/
theorem HasBadCurve.of_primeField {p : ℕ} [Fact p.Prime]
    (h : HasBadCurve (ZMod p)) (K : Type) [Field K] [CharP K p] : HasBadCurve K :=
  h.baseExtend (ZMod.castHom (dvd_refl p) K)

theorem PrimeFieldConjectureC.implies_conjectureC (h : PrimeFieldConjectureC) :
    ConjectureC := by
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨ZMod p, inferInstance, inferInstance, h p hp⟩

/-- The local-ring lifting obstruction in the public `Solution.lean`. -/
def PrimeLocalConclusion {k : Type} [Field k] {C : Scheme} (i : C ⟶ P3 (.of k)) : Prop :=
  ∀ (K : Type) [Field K] (f : k →+* K)
    (R : Type) [CommRing R] [IsDomain R] [CharZero R] [IsLocalRing R] [IsNoetherianRing R]
    (red : R →+* K), Function.Surjective red →
    ¬ HasFlatEmbeddedLift (extended i (CommRingCat.ofHom f)) (CommRingCat.ofHom red)

/-- The strengthened statement in the public `Solution.lean` follows by
extending the prime-field witness to its algebraic closure. -/
theorem PrimeFieldConjectureC.implies_solution (h : PrimeFieldConjectureC)
    (p : ℕ) (hp : p.Prime) :
    ∃ (k : Type) (_ : Field k), CharP k p ∧ IsAlgClosed k ∧
      ∃ (C : Scheme) (i : C ⟶ P3 (.of k)),
        Nonempty C ∧ IsClosedImmersion i ∧
        SmoothOfRelativeDimension 1 (i ≫ structureMap (.of k)) ∧
        GeometricallyIntegral (i ≫ structureMap (.of k)) ∧
        NoCharZeroLift i ∧ PrimeLocalConclusion i := by
  let : Fact p.Prime := ⟨hp⟩
  let k := AlgebraicClosure (ZMod p)
  let f : ZMod p →+* k := algebraMap (ZMod p) k
  have hchar : CharP k p := charP_of_injective_ringHom f.injective p
  obtain ⟨C, i, hC, hi, hs, hg, hno⟩ := (h p hp).baseExtend f
  refine ⟨k, inferInstance, hchar, inferInstance, C, i, hC, hi, hs, hg, hno, ?_⟩
  intro K _ g R _ _ _ _ _ red hred
  exact hno.no_noetherian_lift hp g red hred

#print axioms NoCharZeroLift.baseExtend
#print axioms HasBadCurve.baseExtend
#print axioms HasBadCurve.of_primeField
#print axioms PrimeFieldConjectureC.implies_conjectureC
#print axioms PrimeFieldConjectureC.implies_solution

end HartshorneC

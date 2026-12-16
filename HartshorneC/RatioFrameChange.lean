module

public import HartshorneC.RatioGenerator
public import HartshorneC.IncidenceCartierPole

/-! Generators for a difference of two divisors.
If the two equations change by α and β, then β times the
transition of the difference of the two divisors is α. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Divisors Stacks.AlgebraicGeometry.SectionsBaseChange
open Stacks.Cohomology.Generators Stacks.SheafOfModules
open Stacks.SheafOfModules.TensorStalkRingedSpace (toTensorSheafSection)
open scoped TensorProduct

namespace HartshorneC.Ratios

variable {X : Scheme.{0}} {U V W : X.Opens} {I J : X.IdealSheafData}

def act (L : X.Modules) {W : X.Opens} (a : Γ(X,W)) (s : Γ(L,W)) : Γ(L,W) := a • s

theorem act_mul (L : X.Modules) {W : X.Opens} (a b : Γ(X,W)) (s : Γ(L,W)) :
    act L (a*b) s = act L a (act L b s) := mul_smul a b s

namespace CartierChart

def negative (C : CartierChart I U) : Generator (negativeTwist' I) U :=
  ⟨C.basis.e, fun _ h => bijective_smulSectionMap_resSection I ⟨U, C.affine⟩ C.span_eq
    C.regular.mem_nonZeroDivisors C.basis_inclusion (op (Over.mk (homOfLE h)))⟩

def positive (C : CartierChart I U) : Generator (divisorSheaf I) U :=
  generatorSectionsOfDualBasisOne I C.basis

def difference (C : CartierChart I U) (E : CartierChart J U) :
    Generator (differenceTwist I J) U :=
  tensorGeneratorSections X.toRingedSpace _ _ U C.positive E.negative

theorem restricted_negative (C : CartierChart I U) (h : W ≤ U) :
    idealInclusionValue I W (narrow h C.negative).val = restrict h C.equation :=
  C.basis_restrict_inclusion h

theorem change (C : CartierChart I U) (D : CartierChart I V) (h : W ≤ U) (l : W ≤ V) :
    ∃ a : Γ(X,W), IsUnit a ∧
      a * restrict h C.equation = restrict l D.equation ∧
      act (negativeTwist' I) (W := W) a (narrow h C.negative).val =
        (narrow l D.negative).val ∧
      a • (show Γ(divisorSheaf I,W) from (narrow l D.positive).val) =
        (narrow h C.positive).val := by
  obtain ⟨a,ha,he⟩ := unit_between (narrow h C.negative) (narrow l D.negative)
  have heq : a * restrict h C.equation = restrict l D.equation := by
    rw [← C.restricted_negative h, ← D.restricted_negative l, ← he]
    exact (idealSheafSection_smulSectionMap I (V := W) _ a).symm
  refine ⟨a,ha,heq,he,?_⟩
  apply (D.poleCoord l).injective
  change evalPairing I W (a • (show Γ(divisorSheaf I,W) from (narrow l D.positive).val))
      (D.basis.restrict (homOfLE l)).e = _
  erw [evalPairing_smul, smul_eq_mul, C.poleCoord_transition D h l a heq.symm]
  have hl : evalPairing I W (narrow l D.positive).val (D.basis.restrict (homOfLE l)).e = 1 :=
    (D.basis.restrict (homOfLE l)).eval_self
  have hh : C.poleCoord h (narrow h C.positive).val = 1 :=
    (C.basis.restrict (homOfLE h)).eval_self
  erw [hl, hh]

theorem difference_restrict (C : CartierChart I U) (E : CartierChart J U) (h : W ≤ U) :
    (narrow h (C.difference E)).val =
      toTensorSheafSection X.toRingedSpace (divisorSheaf I) (negativeTwist' J)
        (op W) ((narrow h C.positive).val ⊗ₜ[Γ(X,W)] (narrow h E.negative).val) :=
  toTensorSheafSection_restrict X.toRingedSpace _ _ h C.positive.val E.negative.val

abbrev tensorGen (A B : X.Modules) (s : Generator A W) (t : Generator B W) :=
  tensorGeneratorSections X.toRingedSpace A B W s t

theorem tensor_change (A B : X.Modules) (s s' : Generator A W) (t t' : Generator B W)
    (a v e : Γ(X,W)) (ha : act A (W := W) a s'.val = s.val)
    (hv : act B (W := W) v t.val = t'.val)
    (he : act (BranchSheaf.branchTensor A B) (W := W) e (tensorGen A B s' t').val =
      (tensorGen A B s t).val) : v*e = a := by
  let G := BranchSheaf.branchTensor A B
  let z : Generator G W := tensorGen A B s' t
  have h₁ : (tensorGen A B s' t').val = act G (W := W) v z.val := by
    change toTensorSheafSection X.toRingedSpace A B (op W) (s'.val ⊗ₜ[Γ(X,W)] t'.val) = _
    rw [← hv]
    exact toTensorSheafSection_smul_right X.toRingedSpace A B W v s'.val t.val
  have h₂ : (tensorGen A B s t).val = act G (W := W) a z.val := by
    change toTensorSheafSection X.toRingedSpace A B (op W) (s.val ⊗ₜ[Γ(X,W)] t.val) = _
    rw [← ha]
    exact toTensorSheafSection_smul_left X.toRingedSpace A B W a s'.val t.val
  apply (generator_bijective (L := G) z).1
  change act G (W := W) (v*e) z.val = act G (W := W) a z.val
  erw [mul_comm, act_mul G e v z.val, ← h₁, ← h₂]
  exact he

theorem difference_restrict' (C : CartierChart I U) (E : CartierChart J U) (h : W ≤ U) :
    (narrow h (C.difference E)).val = (tensorGen (divisorSheaf I) (negativeTwist' J)
        (narrow h C.positive) (narrow h E.negative)).val :=
  C.difference_restrict E h


theorem difference_transition (C : CartierChart I U) (E : CartierChart J U)
    (D : CartierChart I V) (F : CartierChart J V) (h : W ≤ U) (l : W ≤ V)
    (e : Γ(X,W)) (he : act (differenceTwist I J) (W := W) e (narrow l (D.difference F)).val = (narrow h (C.difference E)).val) :
    ∃ v : Γ(X,W), IsUnit v ∧ v * e * restrict h C.equation = restrict l D.equation ∧
      v * restrict h E.equation = restrict l F.equation := by
  obtain ⟨a,_,ha,_,hd⟩ := C.change D h l
  obtain ⟨v,hv,hy,hv',_⟩ := E.change F h l
  refine ⟨v,hv,?_,hy⟩
  suffices ve : v * e = a by rw [ve, ha]
  apply tensor_change (divisorSheaf I) (negativeTwist' J)
    (narrow h C.positive) (narrow l D.positive) (narrow h E.negative) (narrow l F.negative)
    a v e hd hv'
  rw [← D.difference_restrict' F l, ← C.difference_restrict' E h]
  exact he

end CartierChart

end HartshorneC.Ratios

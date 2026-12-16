module

public import HartshorneC.NodeSquares
public import HartshorneC.DivisorSheafNodeSections

/-! The form of the node criterion used by the numerator prescription.
Only two divisibility tests on each double overlap are needed. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry Module

namespace HartshorneC.BranchSheaf

open Cech

universe u

variable {X : Scheme.{u}} {A B M W : X.Modules} {a : A ⟶ M} {b : B ⟶ M} [Mono a] [Mono b]

def secondBranch (a : A ⟶ M) (b : B ⟶ M) : M ⟶ cokernel a ⊞ cokernel b :=
  cokernel.π b ≫ biprod.inr

abbrev toNodes (a : A ⟶ M) (b : B ⟶ M) : M ⟶ node a b :=
  cokernel.π (biprod.desc a b)

theorem map_comp {U : X.Opens} (j : A ⟶ B) (k : B ⟶ M) (s : (sections U).obj A) :
    (sections U).map (j ≫ k) s = (sections U).map k ((sections U).map j s) :=
  by rw [Functor.map_comp, ConcreteCategory.comp_apply]

omit [Mono a] [Mono b] in
theorem quotient_map_zero {U : X.Opens} (s : (sections U).obj M)
    (hs : ∃ t, (sections U).map a t = s) :
    (sections U).map (cokernel.π a) s = 0 := by
  obtain ⟨t, rfl⟩ := hs
  rw [← map_comp, cokernel.condition]
  rfl

theorem branch_diff {U : X.Opens} (q t : (sections U).obj M)
    (ha : ∃ r, (sections U).map a r = q)
    (hb : ∃ r, (sections U).map b r = q - t) :
    (sections U).map (secondBranch a b) t =
      (sections U).map ((schemeExtension a b).g ≫ (schemeExtension a b).h) q := by
  have hb' := quotient_map_zero _ hb
  rw [map_sub, sub_eq_zero] at hb'
  change _ = (sections U).map (toMiddle a b ≫ kernel.ι (difference a b)) q
  rw [secondBranch, toMiddle, kernel.lift_ι, diagonal, ← Cech.pair_map,
    quotient_map_zero q ha, hb', map_comp]
  unfold Cech.pair
  rw [map_zero, zero_add]

variable {J : Type u} (V : J → X.Opens)

/-- The quadratic coefficients are global on the nodes as soon as the
overlap discrepancies have the specified restrictions to the two branches. -/
theorem glue_pairs (hV : ⊤ ≤ iSup V)
    (c : ∀ i j, (sections (V i ⊓ V j)).obj M)
    (t : ∀ i, (sections (V i)).obj M)
    (ha : ∀ i j, ∃ r, (sections _).map a r = c i j)
    (hb : ∀ i j, ∃ r, (sections _).map b r = c i j - diff V t i j) :
    ∃ s : (sections ⊤).obj (node a b),
      ∀ i, (res (le_top : V i ≤ ⊤)).app _ s =
        (sections _).map (difference a b) ((sections _).map (secondBranch a b) (t i)) := by
  let d := fun i => (sections (V i)).map (secondBranch a b) (t i)
  apply glue V hV (fun i => (sections (V i)).map (difference a b) (d i))
  intro i j
  rw [diff_map]
  unfold d
  rw [diff_map, branch_diff _ _ (ha i j) (hb i j)]
  change (sections _).map (difference a b) ((sections _).map
    (toMiddle a b ≫ kernel.ι (difference a b)) (c i j)) = _
  rw [← map_comp, Category.assoc, kernel.condition, Limits.comp_zero]
  rfl

variable {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
    {ι : Type u} [Fintype ι] (point : ι → X) (frames : ∀ i, FramedNode f a b (point i))
    (q : ∀ i, (stalkFunctor X (point i)).obj W ⟶
      ModuleCat.of (X.presheaf.stalk (point i)) (X.presheaf.stalk (point i)))

/-- Two divisibility tests and the cocycle identity suffice to force
the local square coefficients to vanish modulo the sum of the two ideals. -/
theorem vanishes_in_node_quotient
    : letI := baseLinear f
      ∀ [FiniteDimensional k (Ext.{u} (node a b) W 2)]
    (_interpolate : Function.Surjective (pushoutEvaluation point frames q))
    (_hd : finrank k (Ext.{u} (node a b) W 2) ≤ finrank k (ι → k))
    (_hdual : ∀ s : X.unitModule ⟶ node a b, s ≠ 0 → ∃ t : Ext.{u} (node a b) W 2,
      (Ext.mk₀ s).comp t (zero_add 2) ≠ 0)
    (_hV : ⊤ ≤ iSup V)
    (c : ∀ i j, (sections (V i ⊓ V j)).obj M)
    (_hc : Cocycle V M c) (t : ∀ i, (sections (V i)).obj M)
    (_ha : ∀ i j, ∃ r, (sections _).map a r = c i j)
    (_hb : ∀ i j, ∃ r, (sections _).map b r = c i j - diff V t i j),
    ∀ i, (sections _).map (toNodes a b) (t i) = 0 := by
  let := baseLinear f
  intro hfin interpolate hd hdual hV c hc t ha hb
  obtain ⟨s, hs⟩ := glue_pairs V hV c t ha hb
  let d := fun i => (sections (V i)).map (secondBranch a b) (t i)
  have hz : s = 0 := by
    refine node_section_zero point frames q interpolate hd hdual V hV c hc d ?_ s hs
    intro i j
    exact (diff_map V (secondBranch a b) t i j).trans (branch_diff _ _ (ha i j) (hb i j))
  intro i
  have he := hs i
  rw [hz, map_zero, ← map_comp, secondBranch, right_difference] at he
  have hneg : (sections (V i)).map (-(toNodes a b)) (t i) =
      -((sections (V i)).map (toNodes a b) (t i)) := by rfl
  exact neg_eq_zero.mp (hneg.symm.trans he.symm)

end HartshorneC.BranchSheaf

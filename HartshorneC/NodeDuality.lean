module

public import HartshorneC.NodeQuasicoherent
public import HartshorneC.NodeResidue
public import HartshorneC.SmoothDimension
public import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.YonedaNondegenerateExt
public import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.CohenMacaulay

/-! The duality hypotheses in the node argument follow from smoothness
and properness. No evaluation compatibility of the trace map is needed. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry Module
open Stacks.Duality

namespace HartshorneC.BranchSheaf

open HartshorneC.Cech

universe u

attribute [local instance] ModuleCat.hasDerivedCategory AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable {k : Type u} [Field k] {X : Scheme.{u}} [Nonempty X]
    (f : X ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 2 f]
    {A B M : X.Modules} {a : A ⟶ M} {b : B ⟶ M} [Mono a] [Mono b]

def topExtEquiv (Z : X.Modules) [Z.IsQuasicoherent] :
    letI := baseLinear f
    Ext.{u} Z (dualizingModule f) 2 ≃ₗ[k] (cohomologyOverField k f Z 0 →ₗ[k] k) := by
  let := baseLinear f
  have := SmoothOfRelativeDimension.smooth 2 f
  let E := dualizingModuleExtEquivOfIsProper f (smooth_over_field_CM f)
    (smooth_equidimensional 2 f) 2 (smooth_dimension 2 f) Z 0
  exact (Ext.homLinearEquiv (R := k) (X := Z) (Y := dualizingModule f) (n := 2)).trans E

theorem topExt_detects (Z : X.Modules) [Z.IsQuasicoherent] (s : X.unitModule ⟶ Z)
    (hs : s ≠ 0) : ∃ t : Ext.{u} Z (dualizingModule f) 2, (Ext.mk₀ s).comp t (zero_add 2) ≠ 0 := by
  have := SmoothOfRelativeDimension.smooth 2 f
  exact exists_ext_comp_ne_zero_of_ne_zero f (smooth_over_field_CM f)
    (smooth_equidimensional 2 f) 2 (smooth_dimension 2 f) Z 2 0 (zero_add 2)
      (Ext.mk₀ s) ((Ext.mk₀_eq_zero_iff s).not.mpr hs)

variable {ι : Type u} [Fintype ι] (point : ι → X) (frames : ∀ i, FramedNode f a b (point i))
    (hoff : ∀ p : X, (¬ ∃ i, point i = p) →
      IsIso ((stalkFunctor X p).map a) ∨ IsIso ((stalkFunctor X p).map b))

include hoff in
/-- The node obstruction with geometric, finiteness and interpolation
hypotheses only. The first-branch coefficient vanishes, and the second
branch coefficient is the difference of the prescribed local terms. -/
theorem node_criterion [A.IsQuasicoherent] [B.IsQuasicoherent] [M.IsQuasicoherent]
    (q : ∀ i, (stalkFunctor X (point i)).obj (dualizingModule f) ⟶
      ModuleCat.of (X.presheaf.stalk (point i)) (X.presheaf.stalk (point i)))
    (interpolate : Function.Surjective (pushoutEvaluation point frames q))
    {J : Type u} (V : J → X.Opens) (hV : ⊤ ≤ iSup V)
    (c : ∀ i j, (sections (V i ⊓ V j)).obj M)
    (hc : Cocycle V M c) (t : ∀ i, (sections (V i)).obj M)
    (ha : ∀ i j, ∃ r, (sections _).map a r = c i j)
    (hb : ∀ i j, ∃ r, (sections _).map b r = c i j - diff V t i j) :
    ∀ i, (sections _).map (toNodes a b) (t i) = 0 := by
  let := baseLinear f
  have := node_quasicoherent a b
  obtain ⟨hf, hd⟩ := node_bounds_of_ext_equiv point frames hoff (topExtEquiv f (node a b))
  exact vanishes_in_node_quotient V point frames q interpolate hd
    (topExt_detects f (node a b)) hV c hc t ha hb

include hoff in
/-- In a node frame, the numerator correction belongs to the ideal of
the two branches as soon as its negative square has the overlap data. -/
theorem correction_mem_node_ideal [A.IsQuasicoherent] [B.IsQuasicoherent] [M.IsQuasicoherent]
    (q : ∀ i, (stalkFunctor X (point i)).obj (dualizingModule f) ⟶
      ModuleCat.of (X.presheaf.stalk (point i)) (X.presheaf.stalk (point i)))
    (interpolate : Function.Surjective (pushoutEvaluation point frames q))
    {J : Type u} (V : J → X.Opens) (hV : ⊤ ≤ iSup V)
    (c : ∀ i j, (sections (V i ⊓ V j)).obj M)
    (hc : Cocycle V M c) (t : ∀ i, (sections (V i)).obj M)
    (ha : ∀ i j, ∃ r, (sections _).map a r = c i j)
    (hb : ∀ i j, ∃ r, (sections _).map b r = c i j - diff V t i j) :
    ∀ i n (hp : point n ∈ V i) (T : X.presheaf.stalk (point n)),
      (frames n).frameM.hom (M.presheaf.germ (V i) (point n) hp (t i)) = -(T^2) →
      T ∈ Ideal.span ({(frames n).x, (frames n).y} : Set (X.presheaf.stalk (point n))) := by
  intro i n hp T he
  exact (frames n).local_square_mem hp T (t i) he
    (node_criterion f point frames hoff q interpolate V hV c hc t ha hb i)

end HartshorneC.BranchSheaf

module
public import HartshorneC.OddPencilChart
public import StacksFrontier.AlgebraicGeometry.Modules.InvertibleStalkCoordinate

/-! Compatibility of the pencil ratios on overlapping trivializations. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing
open Stacks.ProjectiveFromSections Stacks.Ample Stacks.Divisors
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L]

def ratioOn (t s : Γ(L,⊤)) (U : X.Opens) (h : U ≤ nvOpen L t) : Γ(U.toScheme,⊤) :=
  ratioSectionsLinear f t U h s

def pencil (t s : Γ(L,⊤)) (U : X.Opens) (h : U ≤ nvOpen L t) :=
  lineMap (U.ι ≫ f) (ratioOn f t s U h)

theorem ratioOn_res (t s : Γ(L,⊤)) {U V : X.Opens} (h : V ≤ nvOpen L t) (i : U ≤ V) :
    (X.homOfLE i).appTop (ratioOn f t s V h) = ratioOn f t s U (i.trans h) := by
  change (X.homOfLE i).appTop (V.topIso.inv (div t h (resT V s))) =
    U.topIso.inv (div t _ (resT U s))
  rw [Stacks.ProjectiveFromSections.homOfLE_appTop_topIso_inv]
  apply congrArg U.topIso.inv
  apply eq_div
  rw [← resM_resT i t, ← resM_smul, div_smul, resM_resT]

theorem pencil_res (t s : Γ(L,⊤)) {U V : X.Opens} (h : V ≤ nvOpen L t) (i : U ≤ V) :
    X.homOfLE i ≫ pencil f t s V h = pencil f t s U (i.trans h) := by
  unfold pencil lineMap
  rw [AffineSpace.comp_homOfVector, ← Category.assoc, Scheme.homOfLE_ι]
  simp only [Function.comp_def, ratioOn_res]

theorem ratioOn_mul (t s b : Γ(L,⊤)) {U : X.Opens}
    (ht : U ≤ nvOpen L t) (hb : U ≤ nvOpen L b) :
    ratioOn f t s U ht * ratioOn f b t U hb = ratioOn f b s U hb := by
  change U.topIso.inv (div t ht (resT U s)) * U.topIso.inv (div b hb (resT U t)) =
    U.topIso.inv (div b hb (resT U s))
  rw [← map_mul]
  apply congrArg U.topIso.inv
  apply eq_div
  rw [mul_smul, div_smul, div_smul]

theorem ratioOn_unit (t b : Γ(L,⊤)) {U : X.Opens}
    (ht : U ≤ nvOpen L t) (hb : U ≤ nvOpen L b) :
    IsUnit (ratioOn f b t U hb) :=
  (Stacks.ProjectiveSpaceChartRatio.ratioUnit t b ht hb).isUnit.map U.topIso.inv.hom

theorem stalk_ratioOn (t s : Γ(L,⊤)) {U : X.Opens} (ht : U ≤ nvOpen L t) (y : U.toScheme) :
    Ideal.span {(U.toScheme.presheaf.Γgerm y).hom (ratioOn f t s U ht)} =
      Ideal.map (U.ι.stalkMap y).hom (IdealSheafData.stalk (AlgebraicGeometry.zeroScheme X L s) (U.ι y)) := by
  have hb := Stacks.EnriquesSeveriZariski.isStalkBasis_Γgerm_of_mem_nonvanishingLocus L t
    (show U.ι y ∈ nonvanishingLocus L t from ht y.property)
  rw [stalk_zero_equation L s _ hb.coord, Ideal.map_span, Set.image_singleton]
  exact congrArg (fun z => Ideal.span {z}) (germ_ratioSectionsLinear_eq_coord f t s U ht y hb)

#print axioms stalk_ratioOn
end HartshorneC.OddSplit

module
public import HartshorneC.OddPencilInfinity
public import HartshorneC.OddPencilFinite
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing
open Stacks.ProjectiveFromSections Stacks.Ample Stacks.Divisors
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L] (t s : Γ(L,⊤))
variable [IsAlgClosed k] [SmoothOfRelativeDimension 2 f]

theorem finite_pencil_exceptional [IsProper f] (hL : IsAmple X L)
    (hgen : ∀ x : X, ∃ b : Γ(L,⊤), x ∈ nvOpen L b)
    [SmoothOfRelativeDimension 1 ((AlgebraicGeometry.zeroScheme X L t).subschemeι ≫ f)]
    (hcut : let C := AlgebraicGeometry.zeroScheme X L t
            let D := AlgebraicGeometry.zeroScheme X L s
            SmoothOfRelativeDimension 0 ((D.comap C.subschemeι).subschemeι ≫ C.subschemeι ≫ f)) :
    ∃ Z : Set X, Z.Finite ∧ (∀ x ∈ Z, IsClosed ({x} : Set X)) ∧
      Z ⊆ (nvOpen L t : Set X) ∧ (nvOpen L t : Set X) \ pencilGood f t s ⊆ Z := by
  let Z := closure ((nvOpen L t : Set X) \ pencilGood f t s)
  have hc : IsClosed Z := isClosed_closure
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have ha : Z ⊆ (nvOpen L t : Set X) := by
    intro x hx
    by_contra hn
    obtain ⟨y,⟨hy,ht⟩,hcl⟩ := nonempty_inter_closedPoints
      (show (Z ∩ (nvOpen L t : Set X)ᶜ).Nonempty from ⟨x,hx,hn⟩)
      (hc.inter (nvOpen L t).isOpen.isClosed_compl).isLocallyClosed
    have hz (u : Γ(L,⊤)) (hu : y ∉ nvOpen L u) :
        y ∈ (AlgebraicGeometry.zeroScheme X L u).support := by
      rw [← Scheme.IdealSheafData.mem_supportSet_iff_mem_support]
      exact of_not_not fun h => hu ((mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L u y).mpr h)
    have hnear : ∃ V : X.Opens, y ∈ V ∧ V ⊓ nvOpen L t ≤ pencilGood f t s := by
      by_cases hs : y ∈ nvOpen L s
      · exact good_near_infinity f t s y hcl (hz t ht) hs
      obtain ⟨b,hb⟩ := hgen y
      exact good_near_base f t s b y hcl hb (hz t ht) (hz s hs) hcut
    obtain ⟨V,hV,hg⟩ := hnear
    obtain ⟨z,hz,hu,hng⟩ := mem_closure_iff.mp hy V V.isOpen hV
    exact hng (hg ⟨hz,hu⟩)
  have hf := finite_of_avoids_ample f L hL t Z hc (fun _ hx => ha hx)
  refine ⟨Z,hf,?_,ha,subset_closure⟩
  have hfc : IsClosed (Z ∩ closedPoints X) := by
    have h := (hf.inter_of_left (closedPoints X)).isClosed_biUnion (f := fun z => {z})
      (fun z hz => hz.2)
    rwa [Set.biUnion_of_singleton] at h
  have he := JacobsonSpace.closure_inter_closedPoints_eq_closure hc.isLocallyClosed
  rw [hfc.closure_eq, hc.closure_eq] at he
  exact fun x hx => (show x ∈ Z ∩ closedPoints X from he.symm ▸ hx).2

#print axioms finite_pencil_exceptional
end HartshorneC.OddSplit

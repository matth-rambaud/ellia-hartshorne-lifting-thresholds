module

public import HartshorneC.IncidenceOddProjectionChoose
public import HartshorneC.OddPencilExceptional

/-! The smooth open of the first projection coordinate. -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing
open Stacks.ProjectiveFromSections Stacks.Ample Stacks.Divisors HartshorneC.OddSplit

namespace HartshorneC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- After removing the finite exceptional set of the first pencil and
the prescribed singleton point, the first ratio is smooth of dimension
one on a nonempty open. -/
theorem exists_projection_pencil_open
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme} [IsIntegral X]
    (f : X ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 2 f]
    {L : X.Modules} [IsInvertibleModule X L] (hL : IsAmple X L)
    (s₀ s₁ : Γ(L, ⊤)) (x₀ : X) (hx₀ : IsClosed ({x₀} : Set X))
    (h₀ : x₀ ∈ nvOpen L s₀)
    (hgen : ∀ x : X, ∃ t : Γ(L, ⊤), x ∈ nvOpen L t)
    [SmoothOfRelativeDimension 1 ((AlgebraicGeometry.zeroScheme X L s₀).subschemeι ≫ f)]
    (hcut : let C := AlgebraicGeometry.zeroScheme X L s₀
            let D := AlgebraicGeometry.zeroScheme X L s₁
            SmoothOfRelativeDimension 0 ((D.comap C.subschemeι).subschemeι ≫ C.subschemeι ≫ f)) :
    ∃ (Z : Set X) (U : X.Opens) (hU : U ≤ nvOpen L s₀),
      Z.Finite ∧ (∀ x ∈ Z, IsClosed ({x} : Set X)) ∧ Z ⊆ (nvOpen L s₀ : Set X) ∧
      (U : Set X) = (nvOpen L s₀ : Set X) \ (Z ∪ {x₀}) ∧
      SmoothOfRelativeDimension 1 (pencil f s₀ s₁ U hU) ∧
      ∃ u : U.toScheme, IsClosed ({u} : Set U.toScheme) := by
  obtain ⟨Z, hZ, hc, hZ₀, hbad⟩ := finite_pencil_exceptional f s₀ s₁ hL hgen hcut
  have hcZ : IsClosed Z := by
    have H := hZ.isClosed_biUnion (f := fun z => {z}) hc
    rwa [Set.biUnion_of_singleton] at H
  let U : X.Opens :=
    ⟨(nvOpen L s₀ : Set X) \ (Z ∪ {x₀}), (nvOpen L s₀).isOpen.sdiff (hcZ.union hx₀)⟩
  have hU : U ≤ nvOpen L s₀ := fun _ h => h.1
  have hUg : U ≤ pencilGood f s₀ s₁ := by
    intro x hx
    by_contra hn
    exact hx.2 (Or.inl (hbad ⟨hx.1, hn⟩))
  have hsm : SmoothOfRelativeDimension 1 (pencil f s₀ s₁ U hU) := by
    let G := pencilGood f s₀ s₁
    let : SmoothOfRelativeDimension 1 (pencil f s₀ s₁ G (pencilGood_le f s₀ s₁)) :=
      pencilGood_smooth f s₀ s₁
    rw [← pencil_res f s₀ s₁ (pencilGood_le f s₀ s₁) hUg]
    exact SmoothOfRelativeDimension.etale_comp 1 _ _
  have hη : IsGenericPoint (genericPoint X) Set.univ :=
    (IrreducibleSpace.isIrreducible_univ X).isGenericPoint_genericPoint isClosed_univ
  have hη₀ : genericPoint X ∈ nvOpen L s₀ :=
    (hη.mem_open_set_iff (nvOpen L s₀).isOpen).2 ⟨x₀, Set.mem_univ _, h₀⟩
  have hd : topologicalKrullDim X = 2 := topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 2 f
  have hηc : ¬ IsClosed ({genericPoint X} : Set X) := by
    intro h
    have h' : ({genericPoint X} : Set X) = Set.univ := h.closure_eq.symm.trans hη
    have hm (a : X) : a = genericPoint X :=
      Set.mem_singleton_iff.mp (by rw [h']; exact Set.mem_univ _)
    let : Subsingleton X := ⟨fun a b => (hm a).trans (hm b).symm⟩
    let : Subsingleton (IrreducibleCloseds X) := ⟨fun a b =>
      IrreducibleCloseds.ext (a.isIrreducible.nonempty.eq_univ.trans
        b.isIrreducible.nonempty.eq_univ.symm)⟩
    have : topologicalKrullDim X ≤ 0 := Order.krullDim_nonpos_of_subsingleton
    rw [hd] at this
    norm_num at this
  have hUn : (U : Set X).Nonempty := ⟨genericPoint X, hη₀,
    fun h => h.elim (fun h => hηc (hc _ h)) (fun h => hηc (h ▸ hx₀))⟩
  let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints hUn U.isOpen.isLocallyClosed
  refine ⟨Z, U, hU, hZ, hc, hZ₀, rfl, hsm, ⟨x, hx⟩, ?_⟩
  convert hxc.preimage U.ι.continuous using 1
  ext u
  exact ⟨fun h => congrArg (fun z : U.toScheme => U.ι z) h,
    fun h => U.ι.isOpenEmbedding.injective h⟩

/-- The portion of the smooth infinity divisor in the second coordinate
chart is smooth over the field. -/
theorem projection_boundary_curve_smooth
    {k : Type} [Field k] {X : Scheme} (f : X ⟶ Spec (.of k))
    (C : X.IdealSheafData) (U : X.Opens)
    [SmoothOfRelativeDimension 1 (C.subschemeι ≫ f)] :
    SmoothOfRelativeDimension 1 ((C.comap U.ι).subschemeι ≫ U.ι ≫ f) := by
  let j := (C.comapIso U.ι).hom ≫ Limits.pullback.snd U.ι C.subschemeι
  have hj : IsOpenImmersion j := inferInstanceAs
    (IsOpenImmersion ((C.comapIso U.ι).hom ≫ Limits.pullback.snd U.ι C.subschemeι))
  have he : j ≫ C.subschemeι ≫ f = (C.comap U.ι).subschemeι ≫ U.ι ≫ f := by
    rw [show j = _ from rfl, Category.assoc, ← Limits.pullback.condition_assoc,
      C.comapIso_hom_fst_assoc]
  rw [← he]
  exact SmoothOfRelativeDimension.etale_comp 1 j (C.subschemeι ≫ f)

/-- A smooth zero-dimensional transverse cut on a Noetherian surface
has finite support. -/
theorem projection_base_points_finite
    {k : Type} [Field k] {X : Scheme} [NoetherianSpace X] (f : X ⟶ Spec (.of k))
    (C D : X.IdealSheafData)
    (hcut : SmoothOfRelativeDimension 0 ((D.comap C.subschemeι).subschemeι ≫ C.subschemeι ≫ f)) :
    Set.Finite ((C ⊔ D).support : Set X) := by
  let E := D.comap C.subschemeι
  obtain ⟨i, hi⟩ := iterated_cut_iso C D
  let q := E.subschemeι ≫ C.subschemeι ≫ f
  let : SmoothOfRelativeDimension 0 q := hcut
  let : NoetherianSpace E.subscheme :=
    (E.subschemeι ≫ C.subschemeι).isClosedEmbedding.isEmbedding.noetherianSpace
  let : Finite E.subscheme := by
    by_cases h : Nonempty E.subscheme
    · have hdim := (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 0 q).le
      exact Set.finite_univ_iff.mp
        (Stacks.Topology.Dimension.finite_of_topologicalKrullDim_le_zero hdim)
    · let : IsEmpty E.subscheme := not_nonempty_iff.mp h
      exact Finite.of_injective (fun z : E.subscheme => isEmptyElim z : E.subscheme → Empty)
        (fun a _ _ => isEmptyElim a)
  rw [← (C ⊔ D).range_subschemeι]
  apply (Set.finite_range (E.subschemeι ≫ C.subschemeι)).subset
  rintro x ⟨y, rfl⟩
  exact ⟨i.hom y, congrArg (fun m : (C ⊔ D).subscheme ⟶ X => m y) hi⟩

#print axioms projection_boundary_curve_smooth
#print axioms projection_base_points_finite
#print axioms exists_projection_pencil_open

end HartshorneC

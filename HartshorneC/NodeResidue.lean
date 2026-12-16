module

public import HartshorneC.BranchSquares

/-! Vanishing in the sheaf quotient sends a square coefficient to zero
in the actual residue field, with no restriction on characteristic. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry

namespace HartshorneC.BranchSheaf

universe u

variable {X : Scheme.{u}} {A B M : X.Modules} {a : A ⟶ M} {b : B ⟶ M}
    {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
    {p : X} (N : FramedNode f a b p)

private theorem coeff_reduction (x y r : X.presheaf.stalk p)
    (hr : r ∈ Ideal.span ({x, y} : Set (X.presheaf.stalk p))) :
    koszulCoefficient r ≫ ModuleCat.ofHom (koszulQuotient x y) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  change Ideal.Quotient.mk _ (r * s) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ hr)

/-- The map to the quotient of the local ring by both branch equations
factors through the stalk of the global node module. -/
theorem FramedNode.exists_reduction :
    ∃ r : (stalkFunctor X p).obj (node a b) ⟶
      ModuleCat.of (X.presheaf.stalk p)
        (X.presheaf.stalk p ⧸ Ideal.span ({N.x, N.y} : Set (X.presheaf.stalk p))),
      (stalkFunctor X p).map (toNodes a b) ≫ r =
        N.frameM.hom ≫ ModuleCat.ofHom (koszulQuotient N.x N.y) := by
  let G := stalkFunctor X p
  let : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBinaryProducts G
  let q := N.frameM.hom ≫ ModuleCat.ofHom (koszulQuotient N.x N.y)
  have hc : G.map (biprod.desc a b) ≫ q = 0 := by
    rw [← biprod.mapBiprod_hom_desc G, Category.assoc]
    suffices hd : biprod.desc (G.map a) (G.map b) ≫ q = 0 by rw [hd, comp_zero]
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, comp_zero]
      unfold q
      rw [← Category.assoc, N.mapA, Category.assoc,
        coeff_reduction N.x N.y N.x (Ideal.subset_span (by simp)), comp_zero]
    · rw [biprod.inr_desc_assoc, comp_zero]
      unfold q
      rw [← Category.assoc, N.mapB, Category.assoc,
        coeff_reduction N.x N.y N.y (Ideal.subset_span (by simp)), comp_zero]
  let H := isColimitOfHasCokernelOfPreservesColimit G (biprod.desc a b)
  obtain ⟨r, hr⟩ := CokernelCofork.IsColimit.desc' H q hc
  exact ⟨r, hr⟩

theorem FramedNode.square_zero (t : X.presheaf.stalk p)
    (s : (stalkFunctor X p).obj M) (he : N.frameM.hom s = -(t^2))
    (hs : (stalkFunctor X p).map (toNodes a b) s = 0) : N.residue t = 0 := by
  obtain ⟨r, hr⟩ := N.exists_reduction
  have hz : Ideal.Quotient.mk (Ideal.span ({N.x,N.y} : Set (X.presheaf.stalk p)))
      (N.frameM.hom s) = 0 := by
    change (N.frameM.hom ≫ ModuleCat.ofHom (koszulQuotient N.x N.y)) s = 0
    rw [← hr, ConcreteCategory.comp_apply, hs, map_zero]
  have h := Ideal.Quotient.eq_zero_iff_mem.mp hz
  rw [← N.residueKernel, RingHom.mem_ker, he, map_neg, map_pow, neg_eq_zero] at h
  rw [sq, mul_eq_zero] at h
  exact h.elim id id

/-- Evaluate a local section before taking its class modulo the two
branches. This is the form in which the square is used on each open. -/
theorem FramedNode.local_square_zero {U : X.Opens} (hp : p ∈ U)
    (t : X.presheaf.stalk p) (s : (Cech.sections U).obj M)
    (he : N.frameM.hom (M.presheaf.germ U p hp s) = -(t^2))
    (hs : (Cech.sections U).map (toNodes a b) s = 0) : N.residue t = 0 := by
  apply N.square_zero t _ he
  have hg := AlgebraicGeometry.SheafOfModules.stalkMap_germ X.ringCatSheaf p
    (M := M) (N := node a b) (toNodes a b) U hp s
  change (toNodes a b).val.app (Opposite.op U) s = 0 at hs
  exact hg.trans ((congrArg (fun z => (node a b).presheaf.germ U p hp z) hs).trans (map_zero _))

theorem FramedNode.local_square_mem {U : X.Opens} (hp : p ∈ U)
    (t : X.presheaf.stalk p) (s : (Cech.sections U).obj M)
    (he : N.frameM.hom (M.presheaf.germ U p hp s) = -(t^2))
    (hs : (Cech.sections U).map (toNodes a b) s = 0) :
    t ∈ Ideal.span ({N.x, N.y} : Set (X.presheaf.stalk p)) := by
  rw [← N.residueKernel, RingHom.mem_ker]
  exact N.local_square_zero hp t s he hs

end HartshorneC.BranchSheaf

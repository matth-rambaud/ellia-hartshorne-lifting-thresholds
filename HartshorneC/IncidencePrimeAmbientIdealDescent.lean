module

public import HartshorneC.IncidencePrimeIdealDescent
public import HartshorneC.IncidenceCartierAmbient
public import HartshorneC.IncidenceCartierAmbientNodes
public import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural

@[expose] public noncomputable section

namespace HartshorneC

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.ProjectiveCohomology Stacks.BaseAdicFiltration

/-- A scheme-theoretic union of disjoint reduced closed subschemes is reduced. -/
theorem primeProductLineIdeal_reduced {X : Scheme} {ι : Type} [Fintype ι]
    {Z : ι → Scheme} (f : ∀ a, Z a ⟶ X) [∀ a, IsClosedImmersion (f a)]
    [hReduced : ∀ a, IsReduced (Z a)]
    (hd : Pairwise fun i j => Disjoint (Set.range (f i)) (Set.range (f j))) :
    IsReduced (productLineIdeal f).subscheme := by
  let _ (a : ι) := isOpenImmersion_productLineComponent f hd a
  have hcover := (clopen_productLineComponents f hd).iSup_eq_top
  let cover : (productLineIdeal f).subscheme.OpenCover := Scheme.Cover.mkOfCovers ι Z
    (productLineComponent f) (fun x => by
      have hx : x ∈ ⨆ a, (productLineComponent f a).opensRange := hcover ▸ trivial
      obtain ⟨a, y, hy⟩ := Opens.mem_iSup.mp hx
      exact ⟨a, y, hy⟩) (fun _ => inferInstance)
  let _ (a : cover.I₀) : IsReduced (cover.X a) := by
    change IsReduced (Z a)
    exact hReduced a
  exact IsReduced.of_openCover _ cover

theorem primePolynomialP1_reduced (K : Type) [Field K] :
    IsReduced (polynomialP1 (.of K)) := by
  apply isReduced_of_isReduced_stalk

variable {k K α : Type} [Field k] [Field K] [Algebra k K] [Fintype α]
variable [FiniteDimensional k K] [IsGalois k K]

omit [FiniteDimensional k K] [IsGalois k K] in
/-- The product of the kernel ideals of a Galois-stable labelled line family
in the ambient projective space is fixed by coefficient automorphisms. -/
theorem primeAmbientLineIdeal_comap_galois
    (L : α → LineFrame K) (P : ∀ a, (L a).UnitMinor)
    (σ : Gal(K/k)) (e : α ≃ α)
    (hperm : ∀ a, (L a).map σ.toRingHom = L (e a)) :
    (productLineIdeal (fun a => (P a).embedding)).comap (modRed σ.toRingHom) =
      productLineIdeal (fun a => (P a).embedding) := by
  rw [comap_productLineIdeal]
  calc
    _ = ∏ a, (P (e a)).embedding.ker := by
      apply Finset.prod_congr rfl
      intro a _
      let Q : ((L a).map σ.toRingHom).UnitMinor := (hperm a).symm ▸ P (e a)
      have h := (P a).embedding_baseChange_cartesian σ.toRingHom Q
      have hQ : Q.embedding = (P (e a)).embedding :=
        LineFrame.UnitMinor.embedding_congr_frame (hperm a).symm (P (e a))
      rw [hQ] at h
      exact (cartier_ker_eq_comap h.flip).symm
    _ = _ := Fintype.prod_equiv e _ _ (fun _ => rfl)

/-- Over a finite Galois extension, a disjoint Galois-stable line union in
projective three-space is the base change of a reduced closed subscheme. -/
theorem exists_primeAmbientLineIdeal
    (L : α → LineFrame K) (P : ∀ a, (L a).UnitMinor)
    (perm : Gal(K/k) → α ≃ α)
    (hperm : ∀ σ a, (L a).map σ.toRingHom = L (perm σ a))
    (hdisj : Pairwise fun a b => Disjoint (Set.range (P a).embedding)
      (Set.range (P b).embedding)) :
    ∃ I : (polynomialP3 (.of k)).IdealSheafData, IsReduced I.subscheme ∧
      I.comap (modRed (algebraMap k K)) = productLineIdeal (fun a => (P a).embedding) := by
  let J := productLineIdeal (fun a => (P a).embedding)
  have _ : IsReduced (polynomialP1 (.of K)) := primePolynomialP1_reduced K
  have hJ : IsReduced J.subscheme :=
    primeProductLineIdeal_reduced (fun a => (P a).embedding) hdisj
  apply exists_primeIdeal_of_galoisStable_support
    (isPullback_projModelToSpec k K 3 (algebraMap k K)).flip J hJ
  intro σ
  refine ⟨modRed σ.toRingHom, ?_, ?_, ?_⟩
  · change projModelMap 3 σ.toRingHom ≫ projModelMap 3 (algebraMap k K) = _
    rw [projModelMap_comp, show σ.toRingHom.comp (algebraMap k K) = algebraMap k K from
      RingHom.ext σ.commutes]
  · exact projModelMap_comp_projModelToSpec 3 σ.toRingHom
  · have hs := congrArg (fun I : (polynomialP3 (.of K)).IdealSheafData =>
      (I.support : Set (polynomialP3 (.of K))))
      (primeAmbientLineIdeal_comap_galois L P σ (perm σ) (hperm σ))
    rw [Scheme.IdealSheafData.support_comap] at hs
    exact hs

end HartshorneC

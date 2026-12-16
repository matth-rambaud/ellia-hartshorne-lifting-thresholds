module

public import HartshorneC.IncidenceBertiniIntersectionFamily
public import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace HartshorneC

theorem stalkIdeal_ker_eq_ker_stalkMap {X A : Scheme} (a : A ⟶ X) [IsClosedImmersion a] (x : A) :
    IdealSheafData.stalk a.ker (a x) = RingHom.ker (a.stalkMap x).hom := by
  obtain ⟨U, hU, hx, -⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (Opens.mem_top (a x))
  rw [IdealSheafData.stalk_eq_map_germ _ _ ⟨U, hU⟩ hx, Scheme.Hom.ker_apply]
  have h := Stacks.Flatness.ker_stalkMap_eq_map_germ a hU (hU.preimage a) le_rfl hx hx
    (by simpa only [a.appLE_eq_app] using a.app_surjective U hU)
  simpa only [a.appLE_eq_app] using h.symm

theorem stalkIdeal_comap_stalkCongr {X : Scheme} (I : X.IdealSheafData)
    {x y : X} (h : x = y) :
    Ideal.comap (X.presheaf.stalkCongr (Inseparable.of_eq h)).hom.hom
      (IdealSheafData.stalk I y) = IdealSheafData.stalk I x := by
  subst y
  simp [TopCat.Presheaf.stalkCongr]

/-- At a rational schematic crossing the two ideal sheaf stalks generate
the maximal ideal of the ambient local ring. -/
theorem node_stalk_ideals_sup_eq_maximalIdeal {k : Type} [Field k] {X A B : Scheme}
    {a : A ⟶ X} {b : B ⟶ X} [IsClosedImmersion a] [IsClosedImmersion b]
    {s : Spec (.of k) ⟶ A} {t : Spec (.of k) ⟶ B} (h : IsPullback s t a b) :
    let c : Spec (.of k) := IsLocalRing.closedPoint k
    let x := b (t c)
    IdealSheafData.stalk a.ker x ⊔ IdealSheafData.stalk b.ker x =
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  let c : Spec (.of k) := IsLocalRing.closedPoint k
  let e : b (t c) = a (s c) := congrArg (fun m : Spec (.of k) ⟶ X => m c) h.w.symm
  change IdealSheafData.stalk a.ker (b (t c)) ⊔ IdealSheafData.stalk b.ker (b (t c)) = _
  rw [← stalkIdeal_comap_stalkCongr a.ker e, stalkIdeal_ker_eq_ker_stalkMap,
    stalkIdeal_ker_eq_ker_stalkMap, RingHom.comap_ker, sup_comm]
  exact node_stalk_kernels_sup_eq_maximalIdeal h

theorem stalkIdeal_eq_top_of_notMem_support {X : Scheme} (I : X.IdealSheafData) {x : X}
    (hx : x ∉ I.support) : IdealSheafData.stalk I x = ⊤ := by
  rw [Scheme.IdealSheafData.mem_support_iff] at hx
  obtain ⟨U, hU⟩ := not_forall.mp hx
  rw [X.mem_zeroLocus_iff] at hU
  obtain ⟨a, ha, hxa⟩ := by simpa using not_forall.mp hU
  have hxU : x ∈ U.val := X.basicOpen_le a hxa
  rw [IdealSheafData.stalk_eq_map_germ _ _ U hxU]
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha)
    ((X.mem_basicOpen a x hxU).mp hxa)

theorem stalkIdeal_ker_eq_top_of_notMem_range {X A : Scheme} (a : A ⟶ X) [IsClosedImmersion a]
    {x : X} (hx : x ∉ Set.range a) : IdealSheafData.stalk a.ker x = ⊤ := by
  apply stalkIdeal_eq_top_of_notMem_support
  change x ∉ (a.ker.support : Set X)
  rw [a.support_ker, a.isClosedEmbedding.isClosed_range.closure_eq]
  exact hx

theorem stalkIdeal_mul {X : Scheme} (I J : X.IdealSheafData) (x : X) :
    IdealSheafData.stalk (I * J) x = IdealSheafData.stalk I x * IdealSheafData.stalk J x := by
  obtain ⟨U, hU, hx, -⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (Opens.mem_top x)
  simp only [IdealSheafData.stalk_eq_map_germ _ _ ⟨U, hU⟩ hx, Scheme.IdealSheafData.ideal_mul]
  change Ideal.map _ (I.ideal ⟨U, hU⟩ * J.ideal ⟨U, hU⟩) = _
  rw [Ideal.map_mul]

theorem stalkIdeal_finset_prod {X : Scheme} {α : Type} (I : α → X.IdealSheafData) (x : X)
    (s : Finset α) :
    IdealSheafData.stalk (∏ j ∈ s, I j) x = ∏ j ∈ s, IdealSheafData.stalk (I j) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]
      rw [Ideal.one_eq_top]
      change IdealSheafData.stalk (⊤ : X.IdealSheafData) x = ⊤
      apply stalkIdeal_eq_top_of_notMem_support (⊤ : X.IdealSheafData) (x := x)
      rw [show (⊤ : X.IdealSheafData).support = ⊥ by simp]
      exact Set.notMem_empty x
  | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj, stalkIdeal_mul, ih]

theorem stalkIdeal_prod_ker_eq_top {X A : Scheme} {α : Type} [Fintype α]
    (f : α → (A ⟶ X)) (hf : ∀ j, IsClosedImmersion (f j)) {x : X}
    (hx : ∀ j, x ∉ Set.range (f j)) :
    IdealSheafData.stalk (∏ j, (f j).ker) x = ⊤ := by
  rw [stalkIdeal_finset_prod, ← Ideal.one_eq_top]
  exact Finset.prod_eq_one fun j _ => by
    have := hf j
    rw [Ideal.one_eq_top]
    exact stalkIdeal_ker_eq_top_of_notMem_range (f j) (hx j)

theorem stalkIdeal_prod_ker_eq_of_unique {X A : Scheme} {α : Type} [Fintype α]
    (f : α → (A ⟶ X)) (hf : ∀ j, IsClosedImmersion (f j)) {x : X} (j : α)
    (hx : ∀ l, l ≠ j → x ∉ Set.range (f l)) :
    IdealSheafData.stalk (∏ l, (f l).ker) x = IdealSheafData.stalk (f j).ker x := by
  classical
  rw [stalkIdeal_finset_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  rw [Finset.prod_eq_one]
  · rw [mul_one]
  · intro l hl
    have := hf l
    rw [Ideal.one_eq_top]
    exact stalkIdeal_ker_eq_top_of_notMem_range (f l) (hx l (Finset.mem_erase.mp hl).1)

end HartshorneC

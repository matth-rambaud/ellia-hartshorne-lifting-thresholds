module

public import HartshorneC.DivisorObstruction
public import HartshorneC.SurfaceNodes
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.SumPullback

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Divisors Stacks.Chow

namespace HartshorneC

variable {S : Scheme} {ι : Type} [Fintype ι] {Z : ι → Scheme}

/-- The product defining the scheme-theoretic union of a finite family of
closed subschemes. -/
abbrev productLineIdeal (f : ∀ i, Z i ⟶ S) : S.IdealSheafData := ∏ i, (f i).ker

/-- Formation of a product of defining ideals commutes with pullback. -/
theorem comap_productLineIdeal {T : Scheme} (g : T ⟶ S) (f : ∀ i, Z i ⟶ S) :
    (productLineIdeal f).comap g = ∏ i, (f i).ker.comap g := by
  classical
  change (∏ i ∈ (Finset.univ : Finset ι), (f i).ker).comap g = _
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, AlgebraicGeometry.comap_mul, ih, Finset.prod_insert hj]

/-- The product of the effective Cartier line ideals is the ideal of an
effective Cartier divisor. -/
theorem isEffectiveCartierDivisor_productLineIdeal (f : ∀ i, Z i ⟶ S)
    (hf : ∀ i, IsEffectiveCartierDivisor (f i).ker) :
    IsEffectiveCartierDivisor (productLineIdeal f) := by
  classical
  change IsEffectiveCartierDivisor (∏ i ∈ (Finset.univ : Finset ι), (f i).ker)
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Scheme.IdealSheafData.one_eq_top] using
      (isEffectiveCartierDivisor_top (X := S))
  | insert j s hj ih =>
      rw [Finset.prod_insert hj]
      exact isEffectiveCartierDivisor_mul _ _ (hf j) ih

private theorem productLineIdeal_le_ker (f : ∀ i, Z i ⟶ S) (i : ι) :
    productLineIdeal f ≤ (f i).ker := by
  classical
  rw [productLineIdeal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  intro U
  exact Ideal.mul_le_left

/-- The map of a component into the union defined by the product ideal. -/
def productLineComponent (f : ∀ i, Z i ⟶ S) (i : ι) : Z i ⟶ (productLineIdeal f).subscheme :=
  IsClosedImmersion.lift (productLineIdeal f).subschemeι (f i)
    (by rw [Scheme.IdealSheafData.ker_subschemeι]; exact productLineIdeal_le_ker f i)

@[reassoc (attr := simp)] theorem productLineComponent_ι (f : ∀ i, Z i ⟶ S) (i : ι) :
    productLineComponent f i ≫ (productLineIdeal f).subschemeι = f i := by
  simp [productLineComponent]

private theorem closedImmersion_productLineComponent (f : ∀ i, Z i ⟶ S)
    [∀ i, IsClosedImmersion (f i)] (i : ι) : IsClosedImmersion (productLineComponent f i) := by
  have : IsClosedImmersion (productLineComponent f i ≫ (productLineIdeal f).subschemeι) := by
    rw [productLineComponent_ι]
    infer_instance
  exact IsClosedImmersion.of_comp _ (productLineIdeal f).subschemeι

private theorem productLineIdeal_support (f : ∀ i, Z i ⟶ S) [∀ i, IsClosedImmersion (f i)] :
    ((productLineIdeal f).support : Set S) = ⋃ i, Set.range (f i) := by
  classical
  have hs (s : Finset ι) :
      (((∏ i ∈ s, (f i).ker) : S.IdealSheafData).support : Set S) = ⋃ i ∈ s, Set.range (f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Scheme.IdealSheafData.support_mul, Closeds.coe_sup, ih,
        Scheme.Hom.support_ker, (f j).isClosedEmbedding.isClosed_range.closure_eq]
      simp
  simpa only [Finset.mem_univ, Set.iUnion_true] using hs Finset.univ

/-- Pairwise disjoint closed immersions are open components of the
scheme-theoretic union defined by the product ideal. -/
theorem isOpenImmersion_productLineComponent (f : ∀ i, Z i ⟶ S)
    [∀ i, IsClosedImmersion (f i)] (hd : Pairwise fun i j => Disjoint (Set.range (f i)) (Set.range (f j)))
    (i : ι) : IsOpenImmersion (productLineComponent f i) := by
  classical
  let I := productLineIdeal f
  let a := productLineComponent f i
  let U : S.Opens := ⟨(⋃ j : {j : ι // j ≠ i}, Set.range (f j.1))ᶜ,
    (isClosed_iUnion_of_finite fun j : {j : ι // j ≠ i} => (f j.1).isClosedEmbedding.isClosed_range).isOpen_compl⟩
  have hU : Set.range (f i) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    intro x hx hx'
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx'
    exact Set.disjoint_left.mp (hd (Ne.symm j.property)) hx hj
  have hker : I.comap U.ι = (f i).ker.comap U.ι := by
    have htop (j : ι) (hj : j ≠ i) : (f j).ker.comap U.ι = 1 := by
      rw [Scheme.IdealSheafData.one_eq_top, ← Scheme.IdealSheafData.support_eq_bot_iff]
      apply Closeds.ext
      rw [Scheme.IdealSheafData.support_comap]
      change Set.preimage U.ι ((f j).ker.support : Set S) = ∅
      rw [Scheme.Hom.support_ker, (f j).isClosedEmbedding.isClosed_range.closure_eq]
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact y.property (Set.mem_iUnion_of_mem (⟨j, hj⟩ : {j // j ≠ i}) hy)
    rw [comap_productLineIdeal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    rw [Finset.prod_eq_one (fun j hj => htop j (Finset.ne_of_mem_erase hj)), mul_one]
  let c := IsOpenImmersion.lift U.ι (f i) hU
  have hc : c ≫ U.ι = f i := IsOpenImmersion.lift_fac _ _ _
  have hfc : IsPullback c (𝟙 (Z i)) U.ι (f i) := by
    refine IsOpenImmersion.isPullback _ _ _ _ (by simpa only [Category.id_comp] using hc.symm) ?_
    rw [Scheme.Hom.opensRange_of_isIso (𝟙 (Z i))]
    exact Opens.ext (Set.eq_univ_of_forall fun x => hU (Set.mem_range_self x))
  let W := I.subschemeι ⁻¹ᵁ U
  let b := I.subschemeι ∣_ U
  have hb : IsPullback b W.ι U.ι I.subschemeι := isPullback_morphismRestrict _ _
  have hra : Set.range a ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change I.subschemeι (a x) ∈ (U : Set S)
    rw [← Scheme.Opens.range_ι]
    exact hU ⟨x, congrArg (fun m : Z i ⟶ S => m x) (productLineComponent_ι f i).symm⟩
  let m := IsOpenImmersion.lift W.ι a hra
  have hm : m ≫ W.ι = a := IsOpenImmersion.lift_fac _ _ _
  have hmc : m ≫ b = c := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc, hb.w, ← Category.assoc, hm, hc, productLineComponent_ι]
  have : IsClosedImmersion c := by
    have : IsClosedImmersion (c ≫ U.ι) := hc.symm ▸ inferInstanceAs (IsClosedImmersion (f i))
    exact IsClosedImmersion.of_comp _ U.ι
  have hkc : c.ker = b.ker := by
    rw [cartier_ker_eq_comap hfc, ← hker, cartier_ker_eq_comap hb,
      Scheme.IdealSheafData.ker_subschemeι]
  have : IsIso m := IsClosedImmersion.isIso_of_ker_eq c b m hmc hkc
  change IsOpenImmersion a
  rw [← hm]
  infer_instance

/-- The labelled components of the product ideal form a clopen
cover of that closed subscheme. -/
theorem clopen_productLineComponents (f : ∀ i, Z i ⟶ S)
    [∀ i, IsClosedImmersion (f i)] (hd : Pairwise fun i j => Disjoint (Set.range (f i)) (Set.range (f j)))
    [∀ i, IsOpenImmersion (productLineComponent f i)] :
    IsClopenDecomposition fun i ↦ (productLineComponent f i).opensRange where
  disjoint i j hij := Opens.coe_disjoint.mp (Set.disjoint_left.mpr fun x hx hy => by
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    have hxi : (productLineIdeal f).subschemeι x ∈ Set.range (f i) :=
      ⟨a, (congrArg (fun m : Z i ⟶ S => m a) (productLineComponent_ι f i).symm).trans
        (congrArg (productLineIdeal f).subschemeι ha)⟩
    have hxj : (productLineIdeal f).subschemeι x ∈ Set.range (f j) :=
      ⟨b, (congrArg (fun m : Z j ⟶ S => m b) (productLineComponent_ι f j).symm).trans
        (congrArg (productLineIdeal f).subschemeι hb)⟩
    exact Set.disjoint_left.mp (hd hij) hxi hxj)
  iSup_eq_top := by
    apply top_unique
    intro x _
    have hx : (productLineIdeal f).subschemeι x ∈ ⋃ i, Set.range (f i) := by
      rw [← productLineIdeal_support f]
      exact x.property
    obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp hx
    exact Opens.mem_iSup.mpr ⟨i, y, (productLineIdeal f).subschemeι.isClosedEmbedding.injective
      ((congrArg (fun m : Z i ⟶ S => m y) (productLineComponent_ι f i)).trans hy)⟩

#print axioms clopen_productLineComponents

/-- Assemble the labelled line components of an ideal identified with the
product of the defining ideals of pairwise disjoint projective lines. -/
def LineComponents.of_eq_product {K : Type} [Field K]
    (g : S ⟶ polynomialP3 (.of K)) {L : ι → LineFrame K} (P : ∀ a, (L a).UnitMinor)
    (f : ι → (polynomialP1 (.of K) ⟶ S)) [∀ a, IsClosedImmersion (f a)]
    (hf : ∀ a, f a ≫ g = (P a).embedding)
    (hd : Pairwise fun i j => Disjoint (Set.range (f i)) (Set.range (f j)))
    (I : S.IdealSheafData) (hI : I = productLineIdeal f) : LineComponents g I P := by
  subst I
  letI (a : ι) := isOpenImmersion_productLineComponent f hd a
  exact ⟨productLineComponent f, fun _ => inferInstance,
    fun a => (productLineComponent_ι_assoc f a g).trans (hf a),
    clopen_productLineComponents f hd⟩

/-- Cartesian change of the individual line maps identifies the line
components of the pulled-back product ideal. -/
def LineComponents.of_product_baseChange {K : Type} [Field K] {T : Scheme}
    (g : T ⟶ polynomialP3 (.of K)) {L : ι → LineFrame K} (P : ∀ a, (L a).UnitMinor)
    (u : T ⟶ S) (f : ∀ a, Z a ⟶ S) [∀ a, IsClosedImmersion (f a)]
    (f₀ : ∀ _a : ι, polynomialP1 (.of K) ⟶ T) [∀ a, IsClosedImmersion (f₀ a)]
    (v : ∀ a, polynomialP1 (.of K) ⟶ Z a)
    (hc : ∀ a, IsPullback (f₀ a) (v a) u (f a))
    (hf₀ : ∀ a, f₀ a ≫ g = (P a).embedding)
    (hd : Pairwise fun i j => Disjoint (Set.range (f i)) (Set.range (f j))) :
    LineComponents g ((productLineIdeal f).comap u) P := by
  have hI : (productLineIdeal f).comap u = productLineIdeal f₀ := by
    rw [comap_productLineIdeal]
    exact Finset.prod_congr rfl fun a _ => (cartier_ker_eq_comap (hc a)).symm
  apply LineComponents.of_eq_product g P f₀ hf₀ _ _ hI
  intro i j hij
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have hxi : u x ∈ Set.range (f i) :=
    ⟨v i a, (congrArg (fun m : polynomialP1 (.of K) ⟶ S => m a) (hc i).w.symm).trans
      (congrArg u ha)⟩
  have hxj : u x ∈ Set.range (f j) :=
    ⟨v j b, (congrArg (fun m : polynomialP1 (.of K) ⟶ S => m b) (hc j).w.symm).trans
      (congrArg u hb)⟩
  exact Set.disjoint_left.mp (hd hij) hxi hxj

namespace LabelledSurface

variable {p d : ℕ} {k : Type} [Field k] {c : ZMod p →+* k} {D : Configuration c} {q : grading k d}
  (F : LabelledSurface D q)

/-- The first family of the labelled surface, as the subscheme of the
product of its line ideals. -/
def leftLineComponents [Fintype (Option (PrimePoint p))] :
    LineComponents (projectiveHypersurfaceι q)
      (productLineIdeal fun a : Option (PrimePoint p) => F.line (.inl a))
      (D.leftUnitMinor (RingHom.id k)) := by
  letI (a : Option (PrimePoint p)) : IsClosedImmersion (F.line (.inl a)) := F.closed (.inl a)
  exact LineComponents.of_eq_product _ _ _ (fun a => F.hom (.inl a)) F.leftDisjoint _ rfl

/-- The second family of the labelled surface, as the subscheme of the
product of its line ideals. -/
def rightLineComponents [Fintype (Bool ⊕ PrimeLine p)] :
    LineComponents (projectiveHypersurfaceι q)
      (productLineIdeal fun b : Bool ⊕ PrimeLine p => F.line (.inr b))
      (D.rightUnitMinor (RingHom.id k)) := by
  letI (b : Bool ⊕ PrimeLine p) : IsClosedImmersion (F.line (.inr b)) := F.closed (.inr b)
  exact LineComponents.of_eq_product _ _ _ (fun b => F.hom (.inr b)) F.rightDisjoint _ rfl

#print axioms leftLineComponents
#print axioms rightLineComponents
#print axioms LineComponents.of_product_baseChange

end LabelledSurface

end HartshorneC

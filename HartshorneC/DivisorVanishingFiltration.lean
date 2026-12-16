module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace HartshorneC

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Consecutive quotients of an endomorphism filtration form a short exact sequence
when the previous power induces a monomorphism from the first quotient. -/
theorem exists_shortExact_cokernel_filtration {F : C} (μ : ℕ → (F ⟶ F)) (m : ℕ)
    (hcomp : μ 1 ≫ μ m = μ (m + 1))
    (hExact : ∃ hzero : μ 1 ≫ (μ m ≫ cokernel.π (μ (m + 1))) = 0,
      (ShortComplex.mk (μ 1) (μ m ≫ cokernel.π (μ (m + 1))) hzero).Exact) :
    ∃ (d : cokernel (μ 1) ⟶ cokernel (μ (m + 1)))
      (e : cokernel (μ (m + 1)) ⟶ cokernel (μ m))
      (hz : d ≫ e = 0), (ShortComplex.mk d e hz).ShortExact := by
  obtain ⟨hzero, hex⟩ := hExact
  let d := cokernel.desc (μ 1) (μ m ≫ cokernel.π (μ (m + 1))) hzero
  have hd : cokernel.π (μ 1) ≫ d = μ m ≫ cokernel.π (μ (m + 1)) :=
    cokernel.π_desc _ _ _
  have : Mono d := (ShortComplex.exact_iff_mono_cokernel_desc _).mp hex
  have he : μ (m + 1) ≫ cokernel.π (μ m) = 0 := by
    rw [← hcomp, Category.assoc, cokernel.condition, comp_zero]
  let e := cokernel.desc (μ (m + 1)) (cokernel.π (μ m)) he
  have he' : cokernel.π (μ (m + 1)) ≫ e = cokernel.π (μ m) := cokernel.π_desc _ _ _
  have : Epi e := epi_of_epi_fac he'
  have hz : d ≫ e = 0 := by
    apply (cancel_epi (cokernel.π (μ 1))).mp
    rw [← Category.assoc, hd, Category.assoc, he', cokernel.condition, comp_zero]
  refine ⟨d, e, hz, { exact := ?_, mono_f := ‹Mono d›, epi_g := ‹Epi e› }⟩
  apply ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk d e hz)
  refine CokernelCofork.IsColimit.ofπ' _ _ fun f hf => ?_
  have hfac : μ m ≫ (cokernel.π (μ (m + 1)) ≫ f) = 0 := by
    rw [← Category.assoc, ← hd, Category.assoc, hf, comp_zero]
  refine ⟨cokernel.desc (μ m) _ hfac, ?_⟩
  apply (cancel_epi (cokernel.π (μ (m + 1)))).mp
  rw [← Category.assoc, he', cokernel.π_desc]

/-- Vanishing of an Ext group is stable under extensions in its second variable. -/
theorem subsingleton_ext_middle_of_shortExact [HasExt.{w} C] (L : C)
    {S : ShortComplex C} (hS : S.ShortExact) (j : ℕ)
    (hleft : Subsingleton (Ext.{w} L S.X₁ j))
    (hright : Subsingleton (Ext.{w} L S.X₃ j)) :
    Subsingleton (Ext.{w} L S.X₂ j) := by
  refine ⟨fun x y => ?_⟩
  have hz (e : Ext.{w} L S.X₂ j) : e = 0 := by
    obtain ⟨a, ha⟩ := Ext.covariant_sequence_exact₂ L hS e (Subsingleton.elim _ _)
    rw [Subsingleton.elim a 0, Ext.zero_comp] at ha
    exact ha.symm
  exact (hz x).trans (hz y).symm

/-- Vanishing in two adjacent degrees of the long exact Ext sequence forces
vanishing for the quotient. -/
theorem subsingleton_ext_right_of_shortExact [HasExt.{w} C] (L : C)
    {S : ShortComplex C} (hS : S.ShortExact) (j : ℕ)
    (hmiddle : Subsingleton (Ext.{w} L S.X₂ j))
    (hleft : Subsingleton (Ext.{w} L S.X₁ (j + 1))) :
    Subsingleton (Ext.{w} L S.X₃ j) := by
  refine ⟨fun x y => ?_⟩
  have hz (e : Ext.{w} L S.X₃ j) : e = 0 := by
    obtain ⟨a, ha⟩ := Ext.covariant_sequence_exact₃ L hS e rfl (Subsingleton.elim _ _)
    rw [Subsingleton.elim a 0, Ext.zero_comp] at ha
    exact ha.symm
  exact (hz x).trans (hz y).symm

/-- In degree zero, an exact sequence with vanishing Ext¹ against the kernel
induces a surjection on morphism groups from the fixed source. -/
theorem surjective_comp_of_ext_one_left [HasExt.{w} C] (L : C)
    {S : ShortComplex C} (hS : S.ShortExact)
    (hleft : Subsingleton (Ext.{w} L S.X₁ 1)) :
    Function.Surjective (fun a : L ⟶ S.X₂ => a ≫ S.g) := by
  intro z
  obtain ⟨e, he⟩ := Ext.covariant_sequence_exact₃ L hS (Ext.mk₀ z) (zero_add 1)
    (Subsingleton.elim _ _)
  obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective L S.X₂).2 e
  rw [Ext.mk₀_comp_mk₀] at he
  exact ⟨a, (Ext.mk₀_bijective L S.X₃).1 he⟩

/-- Vanishing in the second argument is invariant under isomorphism. -/
theorem subsingleton_ext_of_iso_target [HasExt.{w} C] (L : C) {F G : C} (e : F ≅ G)
    (j : ℕ) (hv : Subsingleton (Ext.{w} L F j)) :
    Subsingleton (Ext.{w} L G j) := by
  refine ⟨fun x y => ?_⟩
  have hxy : x.comp (Ext.mk₀ e.inv) (add_zero j) =
      y.comp (Ext.mk₀ e.inv) (add_zero j) := Subsingleton.elim _ _
  simpa only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, e.inv_hom_id,
    Ext.comp_mk₀_id] using
    congrArg (fun z => z.comp (Ext.mk₀ e.hom) (add_zero j)) hxy

/-- Ext vanishing on the first quotient propagates through a finite quotient
filtration that ends with the original object. -/
theorem subsingleton_ext_of_cokernel_filtration [HasExt.{w} C] (L : C) {F : C}
    (μ : ℕ → (F ⟶ F)) (n j : ℕ) (hn : 0 < n) (hnil : μ n = 0)
    (hcomp : ∀ m < n, μ 1 ≫ μ m = μ (m + 1))
    (hex : ∀ m < n, ∃ hzero : μ 1 ≫ (μ m ≫ cokernel.π (μ (m + 1))) = 0,
      (ShortComplex.mk (μ 1) (μ m ≫ cokernel.π (μ (m + 1))) hzero).Exact)
    (hfirst : Subsingleton (Ext.{w} L (cokernel (μ 1)) j)) :
    Subsingleton (Ext.{w} L F j) := by
  have hlayers (m : ℕ) (hm : m + 1 ≤ n) :
      Subsingleton (Ext.{w} L (cokernel (μ (m + 1))) j) := by
    induction m with
    | zero => exact hfirst
    | succ m ih =>
      have hmn : m + 1 < n := by omega
      obtain ⟨d, e, hz, hs⟩ := exists_shortExact_cokernel_filtration μ (m + 1)
        (hcomp _ hmn) (hex _ hmn)
      exact subsingleton_ext_middle_of_shortExact L hs j hfirst (ih hmn.le)
  let q := cokernel.π (μ n)
  have : IsIso q := cokernel.π_of_zero hnil
  have hlast : Subsingleton (Ext.{w} L (cokernel (μ n)) j) := by
    have h : n - 1 + 1 = n := by omega
    simpa only [h] using hlayers (n - 1) h.le
  refine ⟨fun x y => ?_⟩
  have hxy : x.comp (Ext.mk₀ q) (add_zero j) =
      y.comp (Ext.mk₀ q) (add_zero j) := Subsingleton.elim _ _
  simpa only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, IsIso.hom_inv_id,
    Ext.comp_mk₀_id] using
    congrArg (fun z => z.comp (Ext.mk₀ (inv q)) (add_zero j)) hxy

end HartshorneC

module

public import HartshorneC.DivisorKoszulExt
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits CategoryTheory.Preadditive

namespace HartshorneC.BranchSheaf

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A B M : C} (a : A ⟶ M) (b : B ⟶ M)

/-- Quotient by the sum of the two branches. -/
abbrev node := cokernel (biprod.desc a b)

/-- The two quotient maps from the ambient object. -/
def diagonal : M ⟶ cokernel a ⊞ cokernel b :=
  biprod.lift (cokernel.π a) (cokernel.π b)

/-- The intersection of the two subobjects as a subobject of the ambient
object. -/
def intersectionι : pullback a b ⟶ M :=
  pullback.fst a b ≫ a

/-- The left branch restricts to the node. -/
def leftToNode : cokernel a ⟶ node a b :=
  cokernel.desc a (cokernel.π (biprod.desc a b)) (by
    calc
      a ≫ cokernel.π (biprod.desc a b) =
          (biprod.inl ≫ biprod.desc a b) ≫ cokernel.π (biprod.desc a b) := by
        rw [biprod.inl_desc]
      _ = 0 := by rw [Category.assoc, cokernel.condition, comp_zero])

/-- The right branch restricts to the node. -/
def rightToNode : cokernel b ⟶ node a b :=
  cokernel.desc b (cokernel.π (biprod.desc a b)) (by
    calc
      b ≫ cokernel.π (biprod.desc a b) =
          (biprod.inr ≫ biprod.desc a b) ≫ cokernel.π (biprod.desc a b) := by
        rw [biprod.inr_desc]
      _ = 0 := by rw [Category.assoc, cokernel.condition, comp_zero])

/-- Difference of the two restrictions to the node. -/
def difference : cokernel a ⊞ cokernel b ⟶ node a b :=
  biprod.desc (leftToNode a b) (-rightToNode a b)

@[reassoc] theorem diagonal_difference_zero : diagonal a b ≫ difference a b = 0 := by
  rw [diagonal, difference, biprod.lift_desc, comp_neg, leftToNode, rightToNode,
    cokernel.π_desc, cokernel.π_desc, add_neg_cancel]

@[reassoc] theorem left_difference :
    (cokernel.π a ≫ biprod.inl) ≫ difference a b = cokernel.π (biprod.desc a b) := by
  simp [difference, leftToNode]

@[reassoc] theorem right_difference :
    (cokernel.π b ≫ biprod.inr) ≫ difference a b = -cokernel.π (biprod.desc a b) := by
  simp [difference, rightToNode]

instance difference_epi : Epi (difference a b) := epi_of_epi_fac (left_difference a b)

/-- Difference to the node is the cokernel of diagonal restriction. -/
def differenceIsCokernel :
    IsColimit (CokernelCofork.ofπ (difference a b) (diagonal_difference_zero a b)) := by
  apply CokernelCofork.IsColimit.ofπ'
  intro T z hz
  have hadd : cokernel.π a ≫ biprod.inl ≫ z + cokernel.π b ≫ biprod.inr ≫ z = 0 := by
    have he : diagonal a b = cokernel.π a ≫ biprod.inl + cokernel.π b ≫ biprod.inr :=
      biprod.lift_eq
    simpa only [he, add_comp, Category.assoc] using hz
  have hright : cokernel.π b ≫ biprod.inr ≫ z = -(cokernel.π a ≫ biprod.inl ≫ z) := by
    calc
      _ = (cokernel.π a ≫ biprod.inl ≫ z + cokernel.π b ≫ biprod.inr ≫ z) -
          cokernel.π a ≫ biprod.inl ≫ z := by abel
      _ = _ := by rw [hadd, zero_sub]
  have hsum : biprod.desc a b ≫ (cokernel.π a ≫ biprod.inl ≫ z) = 0 := by
    apply biprod.hom_ext'
    · simp [cokernel.condition_assoc]
    · simp [← neg_eq_iff_eq_neg.mpr hright, cokernel.condition_assoc]
  let d := cokernel.desc (biprod.desc a b) (cokernel.π a ≫ biprod.inl ≫ z) hsum
  refine ⟨d, ?_⟩
  apply biprod.hom_ext'
  · apply (cancel_epi (cokernel.π a)).mp
    exact (by
      calc
        _ = ((cokernel.π a ≫ biprod.inl) ≫ difference a b) ≫ d := by
          simp only [Category.assoc]
        _ = _ := by rw [left_difference]; exact cokernel.π_desc _ _ _)
  · apply (cancel_epi (cokernel.π b)).mp
    calc
      _ = ((cokernel.π b ≫ biprod.inr) ≫ difference a b) ≫ d := by
        simp only [Category.assoc]
      _ = -(cokernel.π a ≫ biprod.inl ≫ z) := by
        rw [right_difference, neg_comp]
        exact congrArg Neg.neg (cokernel.π_desc _ _ _)
      _ = _ := hright.symm

@[reassoc] theorem intersection_diagonal_zero : intersectionι a b ≫ diagonal a b = 0 := by
  apply biprod.hom_ext
  · simp [diagonal, intersectionι, Category.assoc]
  · have he : intersectionι a b = pullback.snd a b ≫ b := pullback.condition
    simp [diagonal, he, Category.assoc]

variable [Mono a] [Mono b]

instance intersectionι_mono : Mono (intersectionι a b) := by
  let : Mono (pullback.fst a b) := (IsPullback.of_hasPullback a b).mono_fst_of_mono
  exact mono_comp _ _

/-- The pullback intersection is the kernel of diagonal restriction. -/
def intersectionIsKernel :
    IsLimit (KernelFork.ofι (intersectionι a b) (intersection_diagonal_zero a b)) := by
  apply KernelFork.IsLimit.ofι'
  intro T z hz
  have ha : z ≫ cokernel.π a = 0 := by
    have he := congrArg (fun r => r ≫ biprod.fst) hz
    simpa [diagonal, Category.assoc] using he
  have hb : z ≫ cokernel.π b = 0 := by
    have he := congrArg (fun r => r ≫ biprod.snd) hz
    simpa [diagonal, Category.assoc] using he
  have he : monoLift a z ha ≫ a = monoLift b z hb ≫ b := by simp
  exact ⟨pullback.lift (monoLift a z ha) (monoLift b z hb) he, by simp [intersectionι]⟩

/-- Restriction to both branches, factored through the kernel of their
difference. -/
def toMiddle : M ⟶ kernel (difference a b) :=
  kernel.lift (difference a b) (diagonal a b) (diagonal_difference_zero a b)

omit [Mono a] [Mono b] in
theorem toMiddle_epi : Epi (toMiddle a b) :=
  (ShortComplex.exact_iff_epi_kernel_lift
    (ShortComplex.mk (diagonal a b) (difference a b) (diagonal_difference_zero a b))).mp
    (ShortComplex.exact_of_g_is_cokernel _ (differenceIsCokernel a b))

omit [Mono a] [Mono b] in
@[reassoc] theorem intersection_toMiddle_zero : intersectionι a b ≫ toMiddle a b = 0 := by
  apply (cancel_mono (kernel.ι (difference a b))).mp
  simp [toMiddle, Category.assoc, intersection_diagonal_zero]

def intersectionIsKernelToMiddle :
    IsLimit (KernelFork.ofι (intersectionι a b) (intersection_toMiddle_zero a b)) := by
  apply KernelFork.IsLimit.ofι'
  intro T z hz
  have hdiag : z ≫ diagonal a b = 0 := by
    have he := congrArg (fun r => r ≫ kernel.ι (difference a b)) hz
    simpa [toMiddle, Category.assoc] using he
  let K := intersectionIsKernel a b
  exact ⟨K.lift (KernelFork.ofι z hdiag), Fork.IsLimit.lift_ι K⟩

/-- The categorical branch-difference two-extension of two subobjects. -/
def extension : TwoExtension (pullback a b) (node a b) where
  B := M
  I := kernel (difference a b)
  D := cokernel a ⊞ cokernel b
  f := intersectionι a b
  g := toMiddle a b
  h := kernel.ι (difference a b)
  k := difference a b
  fg := intersection_toMiddle_zero a b
  hk := kernel.condition (difference a b)
  left := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel _ (intersectionIsKernelToMiddle a b))
    inferInstance (toMiddle_epi a b)
  right := ShortComplex.ShortExact.mk'
    (ShortComplex.kernelSequence_exact _) inferInstance inferInstance

end HartshorneC.BranchSheaf

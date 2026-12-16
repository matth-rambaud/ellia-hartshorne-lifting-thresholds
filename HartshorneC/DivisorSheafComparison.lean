module

public import HartshorneC.DivisorKoszulExt

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace HartshorneC.TwoExtension

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {L Z L' Z' : C} (E : TwoExtension L Z) (E' : TwoExtension L' Z')

/-- The left endpoint of a two-extension is the kernel of its middle
composite. -/
def totalIsKernel : IsLimit (KernelFork.ofι E.f (f := E.g ≫ E.h)
    (by rw [← Category.assoc, E.fg, zero_comp])) := by
  have : Mono E.h := E.right.mono_f
  exact isKernelCompMono E.left.fIsKernel E.h rfl

/-- The right endpoint of a two-extension is the cokernel of its middle
composite. -/
def totalIsCokernel : IsColimit (CokernelCofork.ofπ E.k (f := E.g ≫ E.h)
    (by rw [Category.assoc, E.hk, comp_zero])) := by
  have : Epi E.g := E.left.epi_g
  exact isCokernelEpiComp E.right.gIsCokernel E.g rfl

/-- Isomorphisms of the two middle objects respecting the middle composite
determine an isomorphism of two-extensions. -/
structure MiddleComparison where
  isoB : E.B ≅ E'.B
  isoD : E.D ≅ E'.D
  comm : (E.g ≫ E.h) ≫ isoD.hom = isoB.hom ≫ (E'.g ≫ E'.h)

namespace MiddleComparison

variable {E E'} (c : MiddleComparison E E')

def symm : MiddleComparison E' E where
  isoB := c.isoB.symm
  isoD := c.isoD.symm
  comm := by
    change (E'.g ≫ E'.h) ≫ c.isoD.inv = c.isoB.inv ≫ (E.g ≫ E.h)
    apply (cancel_mono c.isoD.hom).mp
    rw [Category.assoc, c.isoD.inv_hom_id, Category.comp_id, Category.assoc, c.comm,
      c.isoB.inv_hom_id_assoc]

/-- The induced morphism between the kernel endpoints. -/
def leftHom : L ⟶ L' :=
  E'.totalIsKernel.lift (KernelFork.ofι (E.f ≫ c.isoB.hom) (by
    rw [Category.assoc, ← c.comm, ← Category.assoc, ← Category.assoc, E.fg, zero_comp,
      zero_comp]))

@[reassoc] theorem leftHom_comm : c.leftHom ≫ E'.f = E.f ≫ c.isoB.hom :=
  Fork.IsLimit.lift_ι _

/-- The induced morphism between the cokernel endpoints. -/
def rightHom : Z ⟶ Z' :=
  E.totalIsCokernel.desc (CokernelCofork.ofπ (c.isoD.hom ≫ E'.k) (by
    rw [← Category.assoc, c.comm, Category.assoc, Category.assoc, E'.hk, comp_zero, comp_zero]))

@[reassoc] theorem rightHom_comm : E.k ≫ c.rightHom = c.isoD.hom ≫ E'.k :=
  Cofork.IsColimit.π_desc E.totalIsCokernel

def leftIso : L ≅ L' where
  hom := c.leftHom
  inv := c.symm.leftHom
  hom_inv_id := by
    have : Mono E.f := E.left.mono_f
    apply (cancel_mono E.f).mp
    rw [Category.assoc, c.symm.leftHom_comm, c.leftHom_comm_assoc, Category.id_comp]
    change E.f ≫ c.isoB.hom ≫ c.isoB.inv = E.f
    simp
  inv_hom_id := by
    have : Mono E'.f := E'.left.mono_f
    apply (cancel_mono E'.f).mp
    rw [Category.assoc, c.leftHom_comm, c.symm.leftHom_comm_assoc, Category.id_comp]
    change E'.f ≫ c.isoB.inv ≫ c.isoB.hom = E'.f
    simp

def rightIso : Z ≅ Z' where
  hom := c.rightHom
  inv := c.symm.rightHom
  hom_inv_id := by
    have : Epi E.k := E.right.epi_g
    apply (cancel_epi E.k).mp
    rw [← Category.assoc, c.rightHom_comm, Category.assoc, c.symm.rightHom_comm,
      Category.comp_id]
    change c.isoD.hom ≫ c.isoD.inv ≫ E.k = E.k
    simp
  inv_hom_id := by
    have : Epi E'.k := E'.right.epi_g
    apply (cancel_epi E'.k).mp
    rw [← Category.assoc, c.symm.rightHom_comm, Category.assoc, c.rightHom_comm,
      Category.comp_id]
    change c.isoD.inv ≫ c.isoD.hom ≫ E'.k = E'.k
    simp

/-- The induced morphism between the exhibited middle images. -/
def imageHom : E.I ⟶ E'.I :=
  E'.right.fIsKernel.lift (KernelFork.ofι (E.h ≫ c.isoD.hom) (by
    rw [Category.assoc, ← c.rightHom_comm, ← Category.assoc, E.hk, zero_comp]))

@[reassoc] theorem imageHom_comp : c.imageHom ≫ E'.h = E.h ≫ c.isoD.hom :=
  Fork.IsLimit.lift_ι _

@[reassoc] theorem comp_imageHom : E.g ≫ c.imageHom = c.isoB.hom ≫ E'.g := by
  have : Mono E'.h := E'.right.mono_f
  apply (cancel_mono E'.h).mp
  rw [Category.assoc, c.imageHom_comp, ← Category.assoc, c.comm, Category.assoc]

variable [HasExt.{w} C]

/-- The comparison induces the usual relation between the two Yoneda
classes using the endpoint isomorphisms. -/
theorem yoneda_naturality :
    E.yoneda.comp (Ext.mk₀ c.leftIso.hom) (add_zero 2) =
      (Ext.mk₀ c.rightIso.hom).comp E'.yoneda (zero_add 2) :=
  E.yoneda_naturality E' c.leftHom c.rightHom c.isoB.hom c.imageHom c.isoD.hom
    c.leftHom_comm.symm c.comp_imageHom c.imageHom_comp.symm c.rightHom_comm

end MiddleComparison

end HartshorneC.TwoExtension

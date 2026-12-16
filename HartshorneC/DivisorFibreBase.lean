module

public import HartshorneC.DivisorFlat
public import StacksFrontier.AlgebraicGeometry.BaseAdicFiltration.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequence
public import StacksFrontier.AlgebraicGeometry.ProjInclusionDegreeSection.Unit

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.BaseAdicFiltration

namespace HartshorneC

/-- In a ring pushout of a surjection, the extended ideal of its kernel is
the kernel of the opposite map. -/
private theorem fibre_pushout_kernel
    {R A B C : CommRingCat} {f : R ⟶ A} {g : R ⟶ B}
    {a : A ⟶ C} {b : B ⟶ C} (H : IsPushout f g a b)
    (hf : Function.Surjective f) :
    RingHom.ker b.hom = (RingHom.ker f.hom).map g.hom := by
  let I := (RingHom.ker f.hom).map g.hom
  let q := Ideal.Quotient.mk I
  have hle : RingHom.ker f.hom ≤ RingHom.ker (q.comp g.hom) := by
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mem_map_of_mem g.hom hx
  let d := AlgHom.liftOfSurjective f.hom.toIntAlgHom hf
    (q.comp g.hom).toIntAlgHom hle
  have hw : f ≫ CommRingCat.ofHom d.toRingHom = g ≫ CommRingCat.ofHom q := by
    ext x
    exact AlgHom.liftOfSurjective_apply f.hom.toIntAlgHom hf (q.comp g.hom).toIntAlgHom hle x
  let k := H.desc (CommRingCat.ofHom d.toRingHom) (CommRingCat.ofHom q) hw
  apply le_antisymm
  · intro x hx
    have hh := congrArg (fun m : B ⟶ CommRingCat.of (B ⧸ I) => m x)
      (H.inr_desc (CommRingCat.ofHom d.toRingHom) (CommRingCat.ofHom q) hw)
    change k (b x) = q x at hh
    change b x = 0 at hx
    rw [hx, map_zero] at hh
    exact Ideal.Quotient.eq_zero_iff_mem.mp hh.symm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change b (g x) = 0
    have hh := congrArg (fun m : R ⟶ C => m x) H.w
    change a (f x) = b (g x) at hh
    rw [show f x = 0 from hx, map_zero] at hh
    exact hh.symm

/-- The scalar at an open is the restriction of the global scalar. -/
def fibreScalar {A : Type} [CommRing A] {X : Scheme}
    (p : X ⟶ Spec (.of A)) (U : X.Opens) : A →+* Γ(X, U) :=
  (p.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom

theorem fibreScalar_restrict
    {A : Type} [CommRing A] {X : Scheme} (p : X ⟶ Spec (.of A))
    {U V : X.Opens} (i : U ⟶ V) (a : A) :
    X.presheaf.map i.op (fibreScalar p V a) = fibreScalar p U a := by
  have h := p.appLE_map (U := ⊤) (le_top (a := V)) i.op
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h)
    ((Scheme.ΓSpecIso (.of A)).inv a)

/-- Reduction on an affine open of the Cartesian fibre has the principal
kernel obtained by extending the principal kernel of the base reduction. -/
theorem affine_fibre_kernel
    {A K : Type} [CommRing A] [CommRing K] (red : A →+* K) (t : A)
    (hs : Function.Surjective red) (hk : RingHom.ker red = Ideal.span {t})
    {X X₀ : Scheme} {p : X ⟶ Spec (.of A)} {p₀ : X₀ ⟶ Spec (.of K)}
    {u : X₀ ⟶ X}
    (h : IsPullback u p₀ p (Spec.map (CommRingCat.ofHom red)))
    (U : X.Opens) (hU : IsAffineOpen U) :
    RingHom.ker (u.app U).hom = Ideal.span {fibreScalar p U t} := by
  let f := Spec.map (CommRingCat.ofHom red)
  let eA := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
  let eK := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
  have hΓ (x) : eK (f.appTop x) = red (eA x) :=
    congrArg (fun k : Γ(Spec (.of A), ⊤) ⟶ CommRingCat.of K => k x)
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom red))
  have hsurj : Function.Surjective f.appTop := by
    intro y
    obtain ⟨x, hx⟩ := hs (eK y)
    exact ⟨eA.symm x, eK.injective (by rwa [hΓ, eA.apply_symm_apply])⟩
  have hker : RingHom.ker f.appTop.hom = Ideal.span {eA.symm t} := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    have hz : f.appTop x = 0 ↔ red (eA x) = 0 := by
      rw [← hΓ, ← map_zero eK, eK.injective.eq_iff]
    rw [hz, ← RingHom.mem_ker, hk, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨eA.symm y, ?_⟩
      simpa only [map_mul, RingEquiv.symm_apply_apply] using congrArg eA.symm hy
    · rintro ⟨y, rfl⟩
      exact ⟨eA y, by rw [map_mul, eA.apply_symm_apply]⟩
  have ha : (⊤ : (Spec (.of K)).Opens) ≤ f ⁻¹ᵁ (⊤ : (Spec (.of A)).Opens) := by simp
  have hb : U ≤ p ⁻¹ᵁ (⊤ : (Spec (.of A)).Opens) := by simp
  have hc : u ⁻¹ᵁ U = u ⁻¹ᵁ U ⊓ p₀ ⁻¹ᵁ (⊤ : (Spec (.of K)).Opens) := by simp
  have hp := (isIso_pushoutSection_iff h ha hb hc).mp
    (isIso_pushoutSection_of_isAffineOpen h ha hb hc (isAffineOpen_top _) (isAffineOpen_top _) hU)
  have hfapp : f.appLE ⊤ ⊤ ha = f.appTop := f.appLE_eq_app
  change IsPushout (p.appLE ⊤ U hb) (f.appLE ⊤ ⊤ ha) (u.appLE U _ le_rfl) _ at hp
  rw [hfapp, Scheme.Hom.appLE_eq_app u] at hp
  rw [fibre_pushout_kernel hp.flip hsurj, hker, Ideal.map_span, Set.image_singleton]
  rfl

/-- Multiplication of a scheme module by a scalar from the base. -/
def fibreScalarMul {A : Type} [CommRing A] {X : Scheme}
    (p : X ⟶ Spec (.of A)) (F : X.Modules) (a : A) : F ⟶ F where
  val :=
    { app := fun U => ModuleCat.ofHom (LinearMap.lsmul _ _ (fibreScalar p U.unop a))
      naturality := by
        intro U V i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        let y : Γ(F, U.unop) := x
        change fibreScalar p V.unop a • F.presheaf.map i.unop.op y =
          F.presheaf.map i.unop.op (fibreScalar p U.unop a • y)
        rw [F.map_smul, fibreScalar_restrict] }

@[simp] theorem fibreScalarMul_app {A : Type} [CommRing A] {X : Scheme}
    (p : X ⟶ Spec (.of A)) (F : X.Modules) (a : A) (U : X.Opens) (x : Γ(F, U)) :
    (fibreScalarMul p F a).app U x = fibreScalar p U a • x := rfl

/-- The pullback of a scalar is the scalar obtained by reducing its
coefficient on the base. -/
theorem fibreScalar_pullback
    {A K : Type} [CommRing A] [CommRing K] (red : A →+* K)
    {X X₀ : Scheme} {p : X ⟶ Spec (.of A)} {p₀ : X₀ ⟶ Spec (.of K)}
    {u : X₀ ⟶ X}
    (h : IsPullback u p₀ p (Spec.map (CommRingCat.ofHom red)))
    (U : X.Opens) (a : A) :
    u.app U (fibreScalar p U a) = fibreScalar p₀ (u ⁻¹ᵁ U) (red a) := by
  let f := Spec.map (CommRingCat.ofHom red)
  have hpU : U ≤ p ⁻¹ᵁ ⊤ := by simp
  have hfTop : (⊤ : (Spec (.of K)).Opens) ≤ f ⁻¹ᵁ ⊤ := by simp
  have hp₀U : u ⁻¹ᵁ U ≤ p₀ ⁻¹ᵁ ⊤ := by simp
  have happ : p.appLE ⊤ U le_top ≫ u.app U =
      f.appTop ≫ p₀.appLE ⊤ (u ⁻¹ᵁ U) le_top := by
    have hfapp : f.appLE ⊤ ⊤ hfTop = f.appTop := f.appLE_eq_app
    change p.appLE ⊤ U hpU ≫ u.app U = f.appTop ≫ p₀.appLE ⊤ _ hp₀U
    rw [u.app_eq_appLE, ← hfapp]
    simp only [Scheme.Hom.appLE_comp_appLE, h.w]
    rfl
  have hspec : f.appTop ((Scheme.ΓSpecIso (.of A)).inv a) =
      (Scheme.ΓSpecIso (.of K)).inv (red a) := by
    have hn := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom red)
    have hn' := congrArg (fun k : Γ(Spec (.of A), ⊤) ⟶ CommRingCat.of K =>
      k ((Scheme.ΓSpecIso (.of A)).inv a)) hn
    change (Scheme.ΓSpecIso (.of K)).hom (f.appTop ((Scheme.ΓSpecIso (.of A)).inv a)) =
      red ((Scheme.ΓSpecIso (.of A)).hom ((Scheme.ΓSpecIso (.of A)).inv a)) at hn'
    have he := congrArg (fun y : K => (Scheme.ΓSpecIso (.of K)).inv y) hn'
    simpa using he
  change u.app U (p.appLE ⊤ U le_top ((Scheme.ΓSpecIso (.of A)).inv a)) =
    p₀.appLE ⊤ (u ⁻¹ᵁ U) le_top ((Scheme.ΓSpecIso (.of K)).inv (red a))
  rw [← hspec]
  exact congrArg (fun k : Γ(Spec (.of A), ⊤) ⟶ Γ(X₀, u ⁻¹ᵁ U) =>
    k ((Scheme.ΓSpecIso (.of A)).inv a)) happ

/-- The quotient of a module sheaf by the principal base scalar is the
pushforward of its pullback to the Cartesian fibre. -/
theorem fibre_cokernelIso
    {A K : Type} [CommRing A] [CommRing K] (red : A →+* K) (t : A)
    (hs : Function.Surjective red) (hk : RingHom.ker red = Ideal.span {t})
    {X X₀ : Scheme} {p : X ⟶ Spec (.of A)} {p₀ : X₀ ⟶ Spec (.of K)}
    {u : X₀ ⟶ X}
    (h : IsPullback u p₀ p (Spec.map (CommRingCat.ofHom red))) (F : X.Modules) :
    ∃ e : cokernel (fibreScalarMul p F t) ≅
        (Scheme.Modules.pushforward u).obj ((Scheme.Modules.pullback u).obj F),
      cokernel.π (fibreScalarMul p F t) ≫ e.hom =
        (Scheme.Modules.pullbackPushforwardAdjunction u).unit.app F := by
  have : IsClosedImmersion u := MorphismProperty.IsStableUnderBaseChange.of_isPullback h.flip
    (IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom red) hs)
  let μ := fibreScalarMul p F t
  let M := cokernel μ
  have hm : fibreScalarMul p M t = 0 := by
    apply (cancel_epi (cokernel.π μ)).mp
    ext U x
    change (fibreScalarMul p M t).app U ((cokernel.π μ).app U x) = 0
    rw [fibreScalarMul_app, ← Scheme.Modules.Hom.app_smul, ← fibreScalarMul_app]
    change (μ ≫ cokernel.π μ).app U x = 0
    rw [cokernel.condition]
    rfl
  have ht (U : X.Opens) (m : Γ(M, U)) : fibreScalar p U t • m = 0 := by
    rw [← fibreScalarMul_app, hm]
    rfl
  have : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction u).unit.app M) := by
    apply Stacks.ClosedImmersion.isIso_unit_app_of_smul_eq_zero
    intro U a ha m
    refine TopCat.Presheaf.IsSheaf.section_ext M.isSheaf ?_
    intro x hx
    obtain ⟨W, hxW, hWU⟩ := exists_affineOpen_mem_le x U hx
    let r := homOfLE hWU
    refine ⟨W.val, hWU, hxW, ?_⟩
    rw [M.map_smul, map_zero]
    have haW : (u.app W.val).hom (X.presheaf.map r.op a) = 0 := by
      have hh := CategoryTheory.congr_fun (u.c.naturality r.op) a
      simpa only [CommRingCat.comp_apply, ha, map_zero] using hh
    have hmem : X.presheaf.map r.op a ∈ RingHom.ker (u.app W.val).hom := haW
    rw [affine_fibre_kernel red t hs hk h W.val W.property, Ideal.mem_span_singleton] at hmem
    obtain ⟨b, hb⟩ := hmem
    rw [hb, mul_comm, mul_smul, ht, smul_zero]
  let adj := Scheme.Modules.pullbackPushforwardAdjunction u
  have hredt : red t = 0 := RingHom.mem_ker.mp (hk ▸ Ideal.mem_span_singleton_self t)
  have hzero : μ ≫ adj.unit.app F = 0 := by
    ext U x
    change (adj.unit.app F).app U (fibreScalar p U t • x) = 0
    rw [Scheme.Modules.Hom.app_smul]
    let y : Γ((Scheme.Modules.pullback u).obj F, u ⁻¹ᵁ U) := (adj.unit.app F).app U x
    change (u.app U (fibreScalar p U t)) • y = 0
    rw [fibreScalar_pullback red h, hredt, map_zero, zero_smul]
  exact AlgebraicGeometry.exists_cokernelIso_of_isIso_unit_app adj μ hzero

end HartshorneC

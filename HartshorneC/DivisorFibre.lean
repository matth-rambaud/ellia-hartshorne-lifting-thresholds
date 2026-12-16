module

public import HartshorneC.DivisorFibreBase
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.ShortExact
public import StacksFrontier.AlgebraicGeometry.InvertibleRankOneScheme.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkwiseExactness

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.BaseAdicFiltration
open scoped TensorProduct

namespace HartshorneC

/-- Exactness of scalar multiplication on the base passes to a flat
module. -/
theorem flat_module_smul_exact
    {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] [Module.Flat A M]
    (s r : A) (h : Function.Exact (fun x => s * x) (fun x => r * x)) :
    Function.Exact (fun x : M => s • x) (fun x : M => r • x) := by
  have hrs : r * s = 0 := (h s).mpr ⟨1, mul_one s⟩
  let f := LinearMap.lsmul A A s
  let g := LinearMap.lsmul A A r
  change Function.Exact f g at h
  have ht := Module.Flat.rTensor_exact M h
  have hf : f.rTensor M = LinearMap.lsmul A (A ⊗[A] M) s := by
    ext m
    simp [f, TensorProduct.smul_tmul']
  have hg : g.rTensor M = LinearMap.lsmul A (A ⊗[A] M) r := by
    ext m
    simp [g, TensorProduct.smul_tmul']
  rw [hf, hg] at ht
  let e := TensorProduct.lid A M
  intro x
  constructor
  · intro hx
    change r • x = 0 at hx
    have hx' : r • e.symm x = 0 := by rw [← map_smul, hx, map_zero]
    obtain ⟨z, hz⟩ := (ht (e.symm x)).mp hx'
    exact ⟨e z, by simpa using congrArg e hz⟩
  · rintro ⟨y, rfl⟩
    change r • (s • y) = 0
    rw [smul_smul, hrs, zero_smul]

/-- Cancellation on the graded pieces of a flat module over a principal
truncation. -/
theorem flat_trunc_module_graded
    {R M : Type} [CommRing R] [IsDomain R] [AddCommGroup M]
    (π : R) (hπ : π ≠ 0) (n m : ℕ) (hm : m < n)
    [Module (Trunc π n) M] [Module.Flat (Trunc π n) M] (x y : M)
    (hxy : (truncMap π n π) ^ m • x = (truncMap π n π) ^ (m + 1) • y) :
    ∃ z : M, truncMap π n π • z = x := by
  let t := truncMap π n π
  change t ^ m • x = t ^ (m + 1) • y at hxy
  have hex := flat_module_smul_exact (M := M) (t ^ (n - m)) (t ^ m)
    (trunc_parameter_mul_exact π hπ hm.le)
  have hz : t ^ m • (x - t • y) = 0 := by
    rw [smul_sub, smul_smul, ← pow_succ, hxy, sub_self]
  obtain ⟨z, hz⟩ := (hex _).mp hz
  change t ^ (n - m) • z = x - t • y at hz
  have hm' : n - m = 1 + (n - m - 1) := by omega
  refine ⟨y + t ^ (n - m - 1) • z, ?_⟩
  change t • (y + t ^ (n - m - 1) • z) = x
  rw [hm', pow_add, pow_one, ← smul_smul] at hz
  rw [smul_add, hz, add_sub_cancel]

open Stacks.SheafOfModules.FlatShortExact (abStalk stalkModule)

/-- On stalks, a base scalar acts by its image in the local ring. -/
theorem fibreScalarMul_stalk
    {A : Type} [CommRing A] {X : Scheme} (p : X ⟶ Spec (.of A))
    (F : X.Modules) (a : A) (x : X) (z : abStalk F x) :
    letI := stalkAlgebra p x
    letI := stalkModule F x
    (AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x).map
      (fibreScalarMul p F a) z = algebraMap A (X.presheaf.stalk x) a • z := by
  let := stalkAlgebra p x
  let := stalkModule F x
  change _ = algebraMap A (X.presheaf.stalk x) a • z
  obtain ⟨U, hx, y, rfl⟩ := F.presheaf.exists_germ_eq z
  change (AlgebraicGeometry.SheafOfModules.stalkMap X.ringCatSheaf x
      (fibreScalarMul p F a)).hom (F.presheaf.germ U x hx y) = _
  have hg := AlgebraicGeometry.SheafOfModules.stalkMap_germ X.ringCatSheaf x
    (M := F) (N := F) (fibreScalarMul p F a) U hx y
  refine hg.trans ?_
  have hsmul := PresheafOfModules.germ_smul F.val x U hx (fibreScalar p U a) y
  refine hsmul.trans ?_
  let := sectionsAlgebra p U
  let z' : abStalk F x := F.presheaf.germ U x hx y
  exact congrArg (fun r : X.presheaf.stalk x => r • z') (germ_algebraMap p hx a)

/-- Local membership in the image of a morphism of module sheaves. -/
def FibreLocallyInImage {X : Scheme} {F G : X.Modules} (f : F ⟶ G)
    (s : Γ(G, ⊤)) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ y : Γ(F, U),
    f.app U y = G.presheaf.map (homOfLE le_top).op s

/-- A locally divisible section has a local multiple representation at each
point, with the scalar coming from the base. -/
def FibreLocallyDivisible {A : Type} [CommRing A] {X : Scheme}
    (p : X ⟶ Spec (.of A)) (F : X.Modules) (a : A) (s : Γ(F, ⊤)) : Prop :=
  FibreLocallyInImage (fibreScalarMul p F a) s

theorem fibreScalarMul_appTop {A : Type} [CommRing A] {X : Scheme}
    (p : X ⟶ Spec (.of A)) (F : X.Modules) (a : A) (s : Γ(F, ⊤)) :
    (fibreScalarMul p F a).app ⊤ s =
      p.appTop ((Scheme.ΓSpecIso (.of A)).inv a) • s := by
  rw [fibreScalarMul_app]
  change p.appLE ⊤ ⊤ le_top ((Scheme.ΓSpecIso (.of A)).inv a) • s = _
  rw [show p.appLE ⊤ ⊤ le_top = p.appTop from p.appLE_eq_app]

/-- Local divisibility by zero detects a zero global section. -/
theorem fibreLocallyDivisible_zero_iff
    {A : Type} [CommRing A] {X : Scheme} (p : X ⟶ Spec (.of A))
    (F : X.Modules) (s : Γ(F, ⊤)) :
    FibreLocallyDivisible p F 0 s ↔ s = 0 := by
  constructor
  · intro hs
    refine TopCat.Presheaf.IsSheaf.section_ext F.isSheaf ?_
    intro x hx
    obtain ⟨U, hU, y, hy⟩ := hs x
    refine ⟨U, le_top, hU, ?_⟩
    rw [fibreScalarMul_app, map_zero, zero_smul] at hy
    exact hy.symm.trans (map_zero _).symm
  · rintro rfl x
    refine ⟨⊤, trivial, 0, ?_⟩
    exact (map_zero _).trans (map_zero _).symm

/-- At the order of the truncation the local divisibility filtration
vanishes. -/
theorem fibreLocallyDivisible_trunc_order_iff_zero
    {R : Type} [CommRing R] (π : R) (n : ℕ) {X : Scheme}
    (p : X ⟶ Spec (.of (Trunc π n))) (F : X.Modules) (s : Γ(F, ⊤)) :
    FibreLocallyDivisible p F ((truncMap π n π) ^ n) s ↔ s = 0 := by
  have hn : (truncMap π n π) ^ n = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [hn, fibreLocallyDivisible_zero_iff]

/-- Membership in the sheaf image is detected by the quotient on global
sections. -/
theorem fibreLocallyInImage_iff {X : Scheme} {F G : X.Modules} (f : F ⟶ G)
    (s : Γ(G, ⊤)) :
    FibreLocallyInImage f s ↔ (cokernel.π f).app ⊤ s = 0 := by
  let C := cokernel f
  let q := cokernel.π f
  change FibreLocallyInImage f s ↔ q.app ⊤ s = 0
  constructor
  · intro hs
    refine TopCat.Presheaf.IsSheaf.section_ext C.isSheaf ?_
    intro x hx
    obtain ⟨U, hU, y, hy⟩ := hs x
    refine ⟨U, le_top, hU, ?_⟩
    let i : U ⟶ ⊤ := homOfLE le_top
    have hn := CategoryTheory.congr_fun (q.mapPresheaf.naturality i.op) s
    change q.app U (G.presheaf.map i.op s) = C.presheaf.map i.op (q.app ⊤ s) at hn
    change C.presheaf.map i.op (q.app ⊤ s) = C.presheaf.map i.op 0
    rw [← hn, ← hy, map_zero]
    change (f ≫ q).app U y = 0
    rw [cokernel.condition]
    rfl
  · intro hs x
    let T := AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x
    let : PreservesFiniteLimits T := inferInstanceAs
      (PreservesFiniteLimits (AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x))
    let : T.Additive := CategoryTheory.Functor.additive_of_preserves_binary_products _
    have hex := (AlgebraicGeometry.SheafOfModules.exact_iff_stalkFunctor_map_exact
      (O := X.ringCatSheaf) (ShortComplex.cokernelSequence f)).mp
      (ShortComplex.cokernelSequence_exact f) x
    have he := ((ShortComplex.moduleCat_exact_iff _).mp hex)
      (G.presheaf.germ ⊤ x trivial s)
    have hzero : T.map q (G.presheaf.germ ⊤ x trivial s) = 0 := by
      change (AlgebraicGeometry.SheafOfModules.stalkMap X.ringCatSheaf x q).hom
        (G.presheaf.germ ⊤ x trivial s) = 0
      have hg := AlgebraicGeometry.SheafOfModules.stalkMap_germ X.ringCatSheaf x
        (M := G) (N := C) q ⊤ trivial s
      refine hg.trans ?_
      change C.presheaf.germ ⊤ x trivial (q.app ⊤ s) = 0
      rw [hs, map_zero]
    obtain ⟨z, hz⟩ := he hzero
    change T.map f z = _ at hz
    obtain ⟨U, hU, y, rfl⟩ := F.presheaf.exists_germ_eq z
    change (AlgebraicGeometry.SheafOfModules.stalkMap X.ringCatSheaf x f).hom
      (F.presheaf.germ U x hU y) = _ at hz
    have hg := AlgebraicGeometry.SheafOfModules.stalkMap_germ X.ringCatSheaf x
      (M := F) (N := G) f U hU y
    have hz' := hg.symm.trans hz
    obtain ⟨V, hV, i, j, hj⟩ := G.presheaf.germ_eq x hU trivial
      (f.app U y) s hz'
    refine ⟨V, hV, F.presheaf.map i.op y, ?_⟩
    have hn := CategoryTheory.congr_fun (f.mapPresheaf.naturality i.op) y
    change f.app V (F.presheaf.map i.op y) = G.presheaf.map i.op (f.app U y) at hn
    exact hn.trans hj

/-- A monomorphism at the start of an exact sequence identifies its global
sections with the kernel of the next arrow on global sections. -/
private theorem fibre_eval_lift {X : Scheme} (S : ShortComplex X.Modules)
    (hS : S.Exact) [Mono S.f] (s : Γ(S.X₂, ⊤)) (hs : S.g.app ⊤ s = 0) :
    ∃ z : Γ(S.X₁, ⊤), S.f.app ⊤ z = s := by
  let R := X.ringCatSheaf.obj.obj (op (⊤ : X.Opens))
  let E : X.Modules ⥤ ModuleCat R := SheafOfModules.evaluation X.ringCatSheaf (op ⊤)
  let : E.PreservesZeroMorphisms :=
    inferInstanceAs (SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).PreservesZeroMorphisms
  let : PreservesFiniteLimits E := inferInstanceAs
    (PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf (op ⊤)))
  let K := KernelFork.ofι S.f S.zero
  have hK : IsLimit K := hS.fIsKernel
  have hEK := K.mapIsLimit hK E
  let sM : E.obj S.X₂ := s
  let shom : ModuleCat.of R R ⟶ E.obj S.X₂ := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ sM)
  have hshom : shom ≫ E.map S.g = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change (E.map S.g).hom (a • sM) = 0
    rw [map_smul, show (E.map S.g).hom sM = 0 from hs, smul_zero]
  let k := KernelFork.ofι shom hshom
  let z := hEK.lift k (1 : R)
  refine ⟨z, ?_⟩
  have hfac := hEK.fac k WalkingParallelPair.zero
  have hval := congrArg (fun f => f (1 : R)) hfac
  change E.map S.f z = shom (1 : R) at hval
  exact hval.trans (one_smul R sM)

/-- In the range of the filtration, the inverse image of the next
filtration step under scalar multiplication by the current power is the
first step. -/
theorem fibre_graded_exact
    {R : Type} [CommRing R] [IsDomain R] (π : R) (hπ : π ≠ 0)
    (n m : ℕ) (hm : m < n)
    {X : Scheme} (p : X ⟶ Spec (.of (Trunc π n))) [Flat p] (F : X.Modules)
    [SheafOfModules.IsFiniteLocallyFreeOfRank F 1] :
    let t := truncMap π n π
    let μ := fibreScalarMul p F t
    let μm := fibreScalarMul p F (t ^ m)
    let ν := fibreScalarMul p F (t ^ (m + 1))
    ∃ hzero : μ ≫ (μm ≫ cokernel.π ν) = 0,
      (ShortComplex.mk μ (μm ≫ cokernel.π ν) hzero).Exact := by
  let A := Trunc π n
  let t := truncMap π n π
  let μ := fibreScalarMul p F t
  let μm := fibreScalarMul p F (t ^ m)
  let ν := fibreScalarMul p F (t ^ (m + 1))
  let q := cokernel.π ν
  have hcomp : μ ≫ μm = ν := by
    ext U x
    change fibreScalar p U (t ^ m) • (fibreScalar p U t • x) =
      fibreScalar p U (t ^ (m + 1)) • x
    rw [smul_smul, ← map_mul, ← pow_succ]
  have hzero : μ ≫ (μm ≫ q) = 0 := by
    rw [← Category.assoc, hcomp]
    exact cokernel.condition ν
  refine ⟨hzero, ?_⟩
  apply (AlgebraicGeometry.SheafOfModules.exact_iff_stalkFunctor_map_exact
    (O := X.ringCatSheaf) (ShortComplex.mk μ (μm ≫ q) hzero)).2
  intro x
  let T : X.Modules ⥤ _ := AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x
  let S := X.presheaf.stalk x
  let M := abStalk F x
  let : Module S M := stalkModule F x
  let : Algebra A S := stalkAlgebra p x
  let : Module A M := Module.compHom _ (algebraMap A S)
  let : IsScalarTower A S M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Free S M := AlgebraicGeometry.SheafOfModules.free_stalk_of_isFiniteLocallyFreeOfRank F 1 x
  have : Module.Flat A S := flat_stalk_of_flat p x
  have : Module.Flat A M := Module.Flat.trans A S M
  have hmap (a : A) (v : M) : T.map (fibreScalarMul p F a) v = a • v :=
    fibreScalarMul_stalk p F a x v
  have hq := (AlgebraicGeometry.SheafOfModules.exact_iff_stalkFunctor_map_exact
      (O := X.ringCatSheaf) (ShortComplex.cokernelSequence ν)).mp
      (ShortComplex.cokernelSequence_exact ν) x
  rw [ShortComplex.moduleCat_exact_iff]
  intro v hv
  change T.map (μm ≫ q) v = 0 at hv
  have hv' : T.map q (T.map μm v) = 0 := by simpa only [T.map_comp, ModuleCat.comp_apply] using hv
  obtain ⟨y, hy⟩ := ((ShortComplex.moduleCat_exact_iff _).mp hq) (T.map μm v) hv'
  change T.map ν y = T.map μm v at hy
  let vM : M := v
  let yM : M := y
  have hy' : t ^ m • vM = t ^ (m + 1) • yM := by
    exact ((hmap _ yM).symm.trans (hy.trans (hmap _ vM))).symm
  obtain ⟨z, hz⟩ := flat_trunc_module_graded (M := M) π hπ n m hm vM yM hy'
  exact ⟨z, (hmap _ z).trans hz⟩

open Stacks.AlgebraicGeometry.PullbackUnit

/-- Local divisibility by the base parameter is equivalent to vanishing on
the Cartesian special fibre. -/
theorem fibreLocallyDivisible_iff_pullback_zero
    {A K : Type} [CommRing A] [CommRing K] (red : A →+* K) (t : A)
    (hs : Function.Surjective red) (hk : RingHom.ker red = Ideal.span {t})
    {X X₀ : Scheme} {p : X ⟶ Spec (.of A)} {p₀ : X₀ ⟶ Spec (.of K)}
    {u : X₀ ⟶ X}
    (h : IsPullback u p₀ p (Spec.map (CommRingCat.ofHom red))) (F : X.Modules)
    (s : Γ(F, ⊤)) :
    FibreLocallyDivisible p F t s ↔ pullbackSection u F s = 0 := by
  let μ := fibreScalarMul p F t
  obtain ⟨e, he⟩ := fibre_cokernelIso red t hs hk h F
  have hred := congrArg (fun f => f.app ⊤ s) he
  change e.hom.app ⊤ ((cokernel.π μ).app ⊤ s) = pullbackSection u F s at hred
  change FibreLocallyInImage μ s ↔ _
  rw [fibreLocallyInImage_iff, ← hred]
  constructor
  · intro hs₀
    exact (congrArg (e.hom.app ⊤) hs₀).trans (map_zero _)
  · intro hs₀
    have hcomp := congrArg (fun f => f.app ⊤ ((cokernel.π μ).app ⊤ s)) e.hom_inv_id
    change e.inv.app ⊤ (e.hom.app ⊤ ((cokernel.π μ).app ⊤ s)) =
      (cokernel.π μ).app ⊤ s at hcomp
    rw [hs₀] at hcomp
    exact hcomp.symm.trans (map_zero _)

/-- A section locally divisible by the current power of the parameter
admits a divided section on the special fibre. Subtracting the current
power times any lift raises the local divisibility by one. -/
theorem exists_divided_trunc_fibre_section
    {R K : Type} [CommRing R] [IsDomain R] [Field K]
    (π : R) (hπ : π ≠ 0) (n m : ℕ) (hm : m < n)
    (red : Trunc π n →+* K) (hsurj : Function.Surjective red)
    (hker : RingHom.ker red = Ideal.span {truncMap π n π})
    {X X₀ : Scheme} {p : X ⟶ Spec (.of (Trunc π n))} [Flat p]
    {p₀ : X₀ ⟶ Spec (.of K)} {u : X₀ ⟶ X}
    (h : IsPullback u p₀ p (Spec.map (CommRingCat.ofHom red))) (F : X.Modules)
    [hF : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property F]
    (s : Γ(F, ⊤)) (hs : FibreLocallyDivisible p F ((truncMap π n π) ^ m) s) :
    ∃ y : Γ((Scheme.Modules.pullback u).obj F, ⊤),
      ∀ z : Γ(F, ⊤), pullbackSection u F z = y →
        FibreLocallyDivisible p F ((truncMap π n π) ^ (m + 1))
          (s - (fibreScalarMul p F ((truncMap π n π) ^ m)).app ⊤ z) := by
  let t := truncMap π n π
  let μ := fibreScalarMul p F t
  let μm := fibreScalarMul p F (t ^ m)
  let ν := fibreScalarMul p F (t ^ (m + 1))
  let q := cokernel.π ν
  let ρ := μm ≫ q
  have : SheafOfModules.IsFiniteLocallyFreeOfRank F 1 :=
    (Stacks.InvertibleRankOneScheme.stacksIsInvertible_iff_isFiniteLocallyFreeOfRank_one X F).mp
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr hF)
  obtain ⟨hzero, hExact⟩ := fibre_graded_exact π hπ n m hm p F
  change μ ≫ ρ = 0 at hzero
  change (ShortComplex.mk μ ρ hzero).Exact at hExact
  let d := cokernel.desc μ ρ hzero
  have : Mono d := ((ShortComplex.mk μ ρ hzero).exact_iff_mono_cokernel_desc).mp hExact
  have hd : cokernel.π μ ≫ d = ρ := cokernel.π_desc _ _ _
  have hdq : d ≫ cokernel.π ρ = 0 := by
    apply (cancel_epi (cokernel.π μ)).mp
    rw [← Category.assoc, hd, cokernel.condition, comp_zero]
  let S := ShortComplex.mk d (cokernel.π ρ) hdq
  let φ : ShortComplex.cokernelSequence ρ ⟶ S :=
    { τ₁ := cokernel.π μ
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        change cokernel.π μ ≫ d = ρ ≫ 𝟙 _
        rw [Category.comp_id]
        exact hd
      comm₂₃ := by
        change 𝟙 (cokernel ν) ≫ cokernel.π ρ = cokernel.π ρ ≫ 𝟙 _
        simp }
  have : Epi φ.τ₁ := by change Epi (cokernel.π μ); infer_instance
  have : IsIso φ.τ₂ := by change IsIso (𝟙 _); infer_instance
  have : Mono φ.τ₃ := by change Mono (𝟙 _); infer_instance
  have hS : S.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp
    (ShortComplex.cokernelSequence_exact ρ)
  have hqs : (cokernel.π ρ).app ⊤ (q.app ⊤ s) = 0 := by
    apply (fibreLocallyInImage_iff ρ _).mp
    intro x
    obtain ⟨U, hU, y, hy⟩ := hs x
    refine ⟨U, hU, y, ?_⟩
    have hn := CategoryTheory.congr_fun (q.mapPresheaf.naturality
      (homOfLE (le_top (a := U))).op) s
    change q.app U (F.presheaf.map (homOfLE le_top).op s) =
      (cokernel ν).presheaf.map (homOfLE le_top).op (q.app ⊤ s) at hn
    change q.app U (μm.app U y) = _
    rw [hy, hn]
  have : Mono S.f := inferInstanceAs (Mono d)
  obtain ⟨s₀, hs₀⟩ := fibre_eval_lift S hS (q.app ⊤ s) hqs
  obtain ⟨e, he⟩ := fibre_cokernelIso red t hsurj hker h F
  refine ⟨e.hom.app ⊤ s₀, ?_⟩
  intro z hz
  have hred := congrArg (fun f => f.app ⊤ z) he
  change e.hom.app ⊤ ((cokernel.π μ).app ⊤ z) = pullbackSection u F z at hred
  have hinj : Function.Injective (e.hom.app ⊤) := by
    intro a b hab
    have hleft (c : Γ(cokernel μ, ⊤)) : e.inv.app ⊤ (e.hom.app ⊤ c) = c :=
      congrArg (fun f => f.app ⊤ c) e.hom_inv_id
    exact (hleft a).symm.trans ((congrArg (e.inv.app ⊤) hab).trans (hleft b))
  have hz₀ : (cokernel.π μ).app ⊤ z = s₀ := hinj (hred.trans hz)
  apply (fibreLocallyInImage_iff ν _).mpr
  change q.app ⊤ (s - μm.app ⊤ z) = 0
  rw [map_sub, sub_eq_zero]
  calc
    q.app ⊤ s = d.app ⊤ s₀ := hs₀.symm
    _ = d.app ⊤ ((cokernel.π μ).app ⊤ z) := congrArg (d.app ⊤) hz₀.symm
    _ = q.app ⊤ (μm.app ⊤ z) := congrArg (fun f => f.app ⊤ z) hd

end HartshorneC

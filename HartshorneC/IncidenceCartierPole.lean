module

public import HartshorneC.IncidenceCartierFrameTwist
public import HartshorneC.RatioCharts

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite HartshorneC.Cech
open Stacks.Divisors Stacks.SheafOfModules
open Stacks.SheafOfModules (DualBasisOne)

namespace HartshorneC.Ratios

universe u

variable {X : Scheme.{u}}

/-- A principal Cartier ideal on an affine chart, with its designated equation. -/
structure CartierChart (I : X.IdealSheafData) (U : X.Opens) where
  affine : IsAffineOpen U
  equation : Γ(X, U)
  regular : IsRegular equation
  span_eq : I.ideal ⟨U, affine⟩ = Ideal.span {equation}

namespace CartierChart

variable {I : X.IdealSheafData} {U : X.Opens} (C : CartierChart I U)

theorem exists_basisSection : ∃ t : (negativeTwist' I).val.obj (op U),
    idealSheafSection I (V := U) t = C.equation :=
  (mem_ideal_iff_exists_idealSheafSection I ⟨U, C.affine⟩ C.equation).1
    (C.span_eq ▸ Ideal.mem_span_singleton_self C.equation)

def basis : DualBasisOne X.presheaf (structureSheafRing X.toRingedSpace).property
    (negativeTwist' I) U :=
  DualBasisOne.ofSmulBijective U C.exists_basisSection.choose
    (bijective_smulSectionMap_resSection I ⟨U, C.affine⟩ C.span_eq
      C.regular.mem_nonZeroDivisors C.exists_basisSection.choose_spec)

theorem basis_inclusion :
    idealInclusionValue I U C.basis.e = C.equation :=
  C.exists_basisSection.choose_spec

def poleCoordLinear {W : X.Opens} (h : W ≤ U) :
    Γ(divisorSheaf I, W) ≃ₗ[Γ(X, W)] Γ(X, W) := by
  let b := C.basis.restrict (homOfLE h)
  refine LinearEquiv.ofBijective (dualEvalLinearMap I b)
    ⟨fun _ _ hst => dualEval_injective_of_dualBasisOne I b hst, fun t => ?_⟩
  refine ⟨t • (show Γ(divisorSheaf I, W) from b.lam), ?_⟩
  change evalPairing I W (t • (show Γ(divisorSheaf I, W) from b.lam)) b.e = t
  rw [evalPairing_smul, smul_eq_mul]
  change t * (show Γ(X, W) from dualEval b.lam b.e) = t
  exact (congrArg (fun z : Γ(X, W) => t * z) b.eval_self).trans (mul_one t)

def poleCoord {W : X.Opens} (h : W ≤ U) :
    (sections W).obj (divisorSheaf I) ≃+ Γ(X, W) :=
  (C.poleCoordLinear h).toAddEquiv

theorem poleCoord_smul {W : X.Opens} (h : W ≤ U) (t : Γ(X, W))
    (s : Γ(divisorSheaf I, W)) :
    C.poleCoord h (t • s) = t * C.poleCoord h s :=
  (C.poleCoordLinear h).map_smul t s

theorem poleCoord_apply {W : X.Opens} (h : W ≤ U) (s : (sections W).obj (divisorSheaf I)) :
    C.poleCoord h s = evalPairing I W s ((negativeTwist' I).val.map (homOfLE h).op C.basis.e) :=
  rfl

theorem poleCoord_naturality {W W' : X.Opens} (h : W ≤ W') (l : W' ≤ U)
    (s : (sections W').obj (divisorSheaf I)) :
    C.poleCoord (h.trans l) ((res h).app (divisorSheaf I) s) =
      restrict h (C.poleCoord l s) := by
  rw [poleCoord_apply, poleCoord_apply]
  have hm : (negativeTwist' I).val.map (homOfLE (h.trans l)).op C.basis.e =
      (negativeTwist' I).val.map (homOfLE h).op
        ((negativeTwist' I).val.map (homOfLE l).op C.basis.e) := by
    change (negativeTwist' I).val.presheaf.map (homOfLE (h.trans l)).op C.basis.e = _
    rw [show (homOfLE (h.trans l)).op = (homOfLE l).op ≫ (homOfLE h).op from rfl, Functor.map_comp]
    rfl
  rw [hm]
  exact evalSection_naturality X.presheaf (negativeTwist I).val X.unitModule.val
    (homOfLE h).op s ((negativeTwist' I).val.map (homOfLE l).op C.basis.e)

theorem basis_restrict_inclusion {W : X.Opens} (h : W ≤ U) :
    idealInclusionValue I W ((negativeTwist' I).val.map (homOfLE h).op C.basis.e) =
      restrict h C.equation := by
  rw [← C.basis_inclusion]
  exact PresheafOfModules.naturality_apply (idealInclusion I).val (homOfLE h).op C.basis.e

theorem poleCoord_canonical {W : X.Opens} (h : W ≤ U) :
    C.poleCoord h ((canonicalSections I).eval (op W)) = restrict h C.equation := by
  exact (C.poleCoord_apply h _).trans
    ((evalPairing_canonicalSections I W _).trans (C.basis_restrict_inclusion h))

/-- Dual coordinates transform by the ratio of the two ideal equations. -/
theorem poleCoord_transition {V W : X.Opens} (E : CartierChart I V)
    (h : W ≤ U) (l : W ≤ V) (w : Γ(X, W))
    (hw : restrict l E.equation = w * restrict h C.equation)
    (s : (sections W).obj (divisorSheaf I)) :
    E.poleCoord l s = w * C.poleCoord h s := by
  let t : (idealSheafOfModules I).val.obj (op W) :=
    (negativeTwist' I).val.map (homOfLE h).op C.basis.e
  let z := smulSectionMap (𝒪 := X.sheaf.obj)
    (h𝒪 := (structureSheafRing X.toRingedSpace).property) t w
  have hsection : (negativeTwist' I).val.map (homOfLE l).op E.basis.e = z := by
    apply (idealSheafSection_injective I (V := W))
    change idealInclusionValue I W _ = idealSheafSection I z
    rw [E.basis_restrict_inclusion l, show idealSheafSection I z = w * idealInclusionValue I W t
      from idealSheafSection_smulSectionMap I (V := W) t w, show idealInclusionValue I W t = _
      from C.basis_restrict_inclusion h]
    exact hw
  rw [poleCoord_apply, poleCoord_apply, hsection]
  exact evalSection_smul_right X.presheaf (negativeTwist I).val X.unitModule.val (op W) w s t

end CartierChart

namespace Atlas

variable {S T : Scheme.{u}} {J : Type u} {g : S ⟶ T}
    {V : J → T.Opens} {r : ℕ} (H : Atlas g V r)

theorem regular_product (i : J) : IsRegular (H.x₀ i * H.y₀ i) := by
  have hr := H.regular i (V i) le_rfl
  have hres : restrict (g.preimage_mono (le_rfl : V i ≤ V i)) = RingHom.id _ := by
    change (S.presheaf.map (𝟙 (op (g ⁻¹ᵁ V i)))).hom = _
    exact congrArg CommRingCat.Hom.hom (S.presheaf.map_id _)
  rw [hres] at hr
  have hx : IsLeftRegular (H.x₀ i) := hr.1
  have hy : IsLeftRegular (H.y₀ i) := hr.2
  refine ⟨hx.mul hy, ?_⟩
  intro a b hab
  exact (hx.mul hy) (by simpa only [mul_comm (H.x₀ i * H.y₀ i)] using hab)

/-- The two branch equations give the prescribed pole transition on every
subopen of a chart overlap. -/
theorem restrict_product_transition
    (hw : ∀ i j, restrict (g.preimage_mono inf_le_right) (H.x₀ j * H.y₀ j) =
      H.W i j * restrict (g.preimage_mono inf_le_left) (H.x₀ i * H.y₀ i))
    (i j : J) {U : T.Opens} (h : U ≤ V i ⊓ V j) :
    restrict (g.preimage_mono (h.trans inf_le_right)) (H.x₀ j * H.y₀ j) =
      restrict (g.preimage_mono h) (H.W i j) *
        restrict (g.preimage_mono (h.trans inf_le_left)) (H.x₀ i * H.y₀ i) := by
  have h' := congrArg (restrict (g.preimage_mono h)) (hw i j)
  simpa only [map_mul, restrict_restrict] using h'

/-- A principal presentation for the power of the union ideal supplies
the actual pole frames used by the thickening argument. -/
def poleFrameOfPrincipalPower (I : S.IdealSheafData) (n : ℕ)
    (affine : ∀ i, IsAffineOpen (g ⁻¹ᵁ V i))
    (span_eq : ∀ i, (I ^ n).ideal ⟨g ⁻¹ᵁ V i, affine i⟩ =
      Ideal.span {(H.x₀ i * H.y₀ i) ^ n})
    (hw : ∀ i j, restrict (g.preimage_mono inf_le_right) (H.x₀ j * H.y₀ j) =
      H.W i j * restrict (g.preimage_mono inf_le_left) (H.x₀ i * H.y₀ i)) :
    PoleFrame H n (divisorSheaf (I ^ n)) := by
  let C (i : J) : CartierChart (I ^ n) (g ⁻¹ᵁ V i) :=
    ⟨affine i, (H.x₀ i * H.y₀ i)^n, (H.regular_product i).pow n, span_eq i⟩
  refine ⟨fun i _ h => (C i).poleCoord (g.preimage_mono h),
    fun i _ _ h l s => (C i).poleCoord_naturality (g.preimage_mono h) (g.preimage_mono l) s,
    fun i j U h s => ?_⟩
  apply (C i).poleCoord_transition (C j) _ _ _ _ s
  change restrict (g.preimage_mono (h.trans inf_le_right)) ((H.x₀ j * H.y₀ j)^n) =
    restrict (g.preimage_mono h) (H.W i j)^n *
      restrict (g.preimage_mono (h.trans inf_le_left)) ((H.x₀ i * H.y₀ i)^n)
  rw [map_pow, map_pow, H.restrict_product_transition hw i j h, mul_pow]

def poleFrameOfProduct (I J' : S.IdealSheafData) (n : ℕ)
    (affine : ∀ i, IsAffineOpen (g ⁻¹ᵁ V i))
    (hx : ∀ i, I.ideal ⟨g ⁻¹ᵁ V i, affine i⟩ = Ideal.span {H.x₀ i})
    (hy : ∀ i, J'.ideal ⟨g ⁻¹ᵁ V i, affine i⟩ = Ideal.span {H.y₀ i})
    (hw : ∀ i j, restrict (g.preimage_mono inf_le_right) (H.x₀ j * H.y₀ j) =
      H.W i j * restrict (g.preimage_mono inf_le_left) (H.x₀ i * H.y₀ i)) :
    PoleFrame H n (divisorSheaf ((I * J') ^ n)) :=
  H.poleFrameOfPrincipalPower (I * J') n affine (fun i => by
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, Scheme.IdealSheafData.ideal_mul,
      Pi.mul_apply, hx i, hy i, Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow])
    hw

end Atlas

namespace Stage

variable {S T : Scheme.{u}} {J : Type u} {g : S ⟶ T}
    {V : J → T.Opens} {r m : ℕ} {H : Atlas g V r} (P : Stage H m)

include P in
/-- Every stage of positive precision gives the ratio of the two products
on the special fibre. -/
theorem special_product_transition (hm : 0 < m) (i j : J) :
    restrict (g.preimage_mono inf_le_right) (H.x₀ j * H.y₀ j) =
      H.W i j * restrict (g.preimage_mono inf_le_left) (H.x₀ i * H.y₀ i) := by
  have hz : red g (V i ⊓ V j) (H.t (V i ⊓ V j)^m) = 0 := by
    rw [map_pow, H.zero, zero_pow hm.ne']
  have h := (P.change i j).weight (red g (V i ⊓ V j)) hz
  rw [P.weight] at h
  simpa only [map_mul, ← restrict_red, P.hx, P.hy] using h

def poleFrameOfProduct (hm : 0 < m) (I J' : S.IdealSheafData) (n : ℕ)
    (affine : ∀ i, IsAffineOpen (g ⁻¹ᵁ V i))
    (hx : ∀ i, I.ideal ⟨g ⁻¹ᵁ V i, affine i⟩ = Ideal.span {H.x₀ i})
    (hy : ∀ i, J'.ideal ⟨g ⁻¹ᵁ V i, affine i⟩ = Ideal.span {H.y₀ i}) :
    PoleFrame H n (divisorSheaf ((I * J') ^ n)) :=
  H.poleFrameOfProduct I J' n affine hx hy (P.special_product_transition hm)

/-- Pole coordinates for the first-order correction sheaf `𝒪(A+B)`. -/
def poleFrameUnion (hm : 0 < m) (I J' : S.IdealSheafData)
    (affine : ∀ i, IsAffineOpen (g ⁻¹ᵁ V i))
    (hx : ∀ i, I.ideal ⟨g ⁻¹ᵁ V i, affine i⟩ = Ideal.span {H.x₀ i})
    (hy : ∀ i, J'.ideal ⟨g ⁻¹ᵁ V i, affine i⟩ = Ideal.span {H.y₀ i}) :
    PoleFrame H 1 (divisorSheaf (I * J')) := by
  simpa only [pow_one] using P.poleFrameOfProduct hm I J' 1 affine hx hy

end Stage

end HartshorneC.Ratios

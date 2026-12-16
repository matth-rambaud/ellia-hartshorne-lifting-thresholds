module

public import HartshorneC.DivisorWittEtale
public import StacksFrontier.AlgebraicGeometry.Etale.TopologicalProperties.RelativeFrobenius

/-! Regular square decompositions on étale parameter rings in characteristic two. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Frobenius

namespace HartshorneC.WittCurve

universe u

private theorem absoluteFrobenius_appTop_ΓSpecIso (S : Type u) [CommRing S] [CharP S 2]
    (hS : IsInCharacteristic (Spec (.of S)) 2) :
    (absoluteFrobenius _ 2 hS).appTop ≫ (Scheme.ΓSpecIso (.of S)).hom =
      (Scheme.ΓSpecIso (.of S)).hom ≫ CommRingCat.ofHom (frobenius S 2) := by
  ext s
  change (Scheme.ΓSpecIso (.of S)).hom.hom
    ((absoluteFrobenius _ 2 hS).appTop s) = (Scheme.ΓSpecIso (.of S)).hom.hom s ^ 2
  have h : (absoluteFrobenius _ 2 hS).appTop s = s ^ 2 :=
    absoluteFrobenius_app_apply _ 2 hS ⊤ s
  exact (congrArg (Scheme.ΓSpecIso (.of S)).hom.hom h).trans (map_pow _ _ _)

private theorem isPushout_frobenius_of_etale (A B : Type u) [CommRing A] [CommRing B]
    [CharP A 2] [CharP B 2] [Algebra A B] [Algebra.Etale A B] :
    IsPushout (CommRingCat.ofHom (algebraMap A B)) (CommRingCat.ofHom (frobenius A 2))
      (CommRingCat.ofHom (frobenius B 2)) (CommRingCat.ofHom (algebraMap A B)) := by
  let g := CommRingCat.ofHom (algebraMap A B)
  let f := Spec.map g
  let X := Spec (.of A)
  let Y := Spec (.of B)
  let hX : IsInCharacteristic X 2 := isInCharacteristic_spec A 2
  let hY : IsInCharacteristic Y 2 := isInCharacteristic_of_hom f 2 hX
  have hf : Etale f := HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)
  let U := Over.mk f
  let : Etale U.hom := hf
  let F := relativeFrobenius X 2 hX U
  have hF : IsIso ((Over.forget X).map F) := inferInstance
  let e : Y ≅ pullback f (absoluteFrobenius X 2 hX) := asIso ((Over.forget X).map F)
  have hp : IsPullback (absoluteFrobenius Y 2 hY) f f (absoluteFrobenius X 2 hX) :=
    IsPullback.of_iso_pullback ⟨absoluteFrobenius_naturality f 2 hY hX⟩ e
      (relativeFrobenius_fst X 2 hX U) (relativeFrobenius_snd X 2 hX U)
  exact (isPushout_appTop_of_isPullback hp).of_iso
    (Scheme.ΓSpecIso (.of A)) (Scheme.ΓSpecIso (.of B))
    (Scheme.ΓSpecIso (.of A)) (Scheme.ΓSpecIso (.of B))
    (Scheme.ΓSpecIso_naturality g) (absoluteFrobenius_appTop_ΓSpecIso A hX)
    (absoluteFrobenius_appTop_ΓSpecIso B hY) (Scheme.ΓSpecIso_naturality g)

section SquareDecomposition

variable {R : Type u} [CommRing R] [CharP R 2]

private def parameterSquares (z : R) : Subring R where
  carrier := {r | ∃ a b : R, r = a ^ 2 + z * b ^ 2}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a + c, b + d, ?_⟩
    rw [add_sq_of_charTwo, add_sq_of_charTwo]
    ring
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a * c + z * b * d, a * d + b * c, ?_⟩
    rw [add_sq_of_charTwo, add_sq_of_charTwo]
    ring
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨a, b, CharTwo.neg_eq _⟩

variable {k : Type u} [Field k] [CharP k 2] [PerfectRing k 2]
  [Algebra (Polynomial k) R] [Algebra.Etale (Polynomial k) R]

/-- Every regular function on an étale parameter ring in characteristic two is
a square plus the parameter times a square. -/
theorem square_decomposition_of_etale (r : R) :
    ∃ a b : R, r = a ^ 2 + algebraMap (Polynomial k) R Polynomial.X * b ^ 2 := by
  let g := algebraMap (Polynomial k) R
  let z := g Polynomial.X
  let T := parameterSquares z
  let fT := CommRingCat.ofHom ((frobenius R 2).codRestrict T (fun x =>
    ⟨x, 0, by simp [frobenius_def]⟩))
  let gT := CommRingCat.ofHom (g.codRestrict T (fun x => by
    obtain ⟨a, b, h⟩ := polynomial_square_decomposition x
    exact ⟨g a, g b, by simpa only [map_add, map_mul, map_pow, z] using congrArg g h⟩))
  let j := CommRingCat.ofHom T.subtype
  have hf : fT ≫ j = CommRingCat.ofHom (frobenius R 2) := rfl
  have hg : gT ≫ j = CommRingCat.ofHom g := rfl
  have hp := isPushout_frobenius_of_etale (Polynomial k) R
  have hfg : CommRingCat.ofHom g ≫ fT =
      CommRingCat.ofHom (frobenius (Polynomial k) 2) ≫ gT := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f => f x) hp.w
  obtain ⟨d, hd₁, hd₂⟩ := hp.exists_desc fT gT hfg
  have hj : d ≫ j = 𝟙 _ := hp.hom_ext
    (by rw [← Category.assoc, hd₁, hf, Category.comp_id])
    (by rw [← Category.assoc, hd₂, hg, Category.comp_id])
  have hr : r ∈ T := by
    have he : (d r : R) = r := congrArg (fun f => f r) hj
    exact he ▸ (d r).property
  exact hr

end SquareDecomposition

#print axioms square_decomposition_of_etale

end HartshorneC.WittCurve

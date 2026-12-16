module

public import HartshorneC.DivisorWittAffineReduction
public import HartshorneC.DivisorWittCechCorrection

/-! Division of the differences of local lifts of a global section by two
produces a Čech cocycle on the special fibre. Exactness for sections follows
from the actual affine Witt reduction in a pair of compatible frames. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open HartshorneC.Cech

namespace HartshorneC.WittCurve

universe u

variable {X Y : Scheme.{u}} {i : X ⟶ Y} {L : X.Modules} {M : Y.Modules}

abbrev ExactSectionReductionByTwo {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (red : A → B) : Prop :=
  (∀ a, red a = 0 ↔ ∃ b, a = (2 : ℕ) • b) ∧
  (∀ a b, (2 : ℕ) • a = (2 : ℕ) • b ↔ red a = red b)

def fiberSection (red : M ⟶ (Scheme.Modules.pushforward i).obj L) (U : Y.Opens)
    (s : Γ(M, U)) : Γ(L, i ⁻¹ᵁ U) := red.app U s

/-- A pair of compatible frames transports exact reduction of rings to
exact reduction of sections of a line bundle. -/
theorem exact_reduction_sections_in_frame
    (red : M ⟶ (Scheme.Modules.pushforward i).obj L) (U : Y.Opens)
    (e : Γ(M, U)) (h : ExactReductionByTwo (i.app U).hom)
    (he : Function.Bijective (fun a : Γ(Y, U) => a • e))
    (hf : Function.Bijective (fun a : Γ(X, i ⁻¹ᵁ U) => a • fiberSection red U e)) :
    ExactSectionReductionByTwo (red.app U) := by
  have hs (a : Γ(Y, U)) : fiberSection red U (a • e) = (i.app U a) • fiberSection red U e :=
    Scheme.Modules.Hom.app_smul red a e
  have hd (a : Γ(Y, U)) : (2 : ℕ) • (a • e) = (2 * a) • e := by
    rw [two_nsmul, two_mul, add_smul]
  refine ⟨?_, ?_⟩
  · intro s
    obtain ⟨a, rfl⟩ := he.surjective s
    constructor
    · intro hz
      change fiberSection red U (a • e) = 0 at hz
      have ha : i.app U a = 0 := hf.injective (by rw [← hs, hz, zero_smul])
      obtain ⟨b, hb⟩ := (h.kernel_eq_doubles a).mp ha
      exact ⟨b • e, by rw [hd, ← hb]⟩
    · rintro ⟨s, hs'⟩
      obtain ⟨b, hb⟩ := he.surjective s
      rw [← hb, hd] at hs'
      have ha := (h.kernel_eq_doubles a).2 ⟨b, he.injective hs'⟩
      change fiberSection red U (a • e) = 0
      rw [hs, ha, zero_smul]
  · intro s t
    obtain ⟨a, rfl⟩ := he.surjective s
    obtain ⟨b, rfl⟩ := he.surjective t
    change (2 : ℕ) • (a • e) = (2 : ℕ) • (b • e) ↔
      fiberSection red U (a • e) = fiberSection red U (b • e)
    rw [hd, hd, he.injective.eq_iff, hs, hs, hf.injective.eq_iff]
    exact h.double_eq_iff a b

variable {J : Type u} {U : J → Y.Opens}

/-- Reduction of a lifted coboundary is the coboundary of the reductions,
now viewed as sections on the corresponding opens of the special fibre. -/
theorem reduce_diff_lifted (red : M ⟶ (Scheme.Modules.pushforward i).obj L)
    (t : ∀ a, Γ(M, U a)) (a b : J) :
    red.app (U a ⊓ U b) (diff U t a b) =
      diff (fun c => i ⁻¹ᵁ U c) (fun c => red.app (U c) (t c)) a b :=
  (diff_map U red t a b).symm

/-- The cocycle of divided coordinate differences exists over the lifted
cover. Reducing the divided lifts gives an actual cocycle on the special
fibre. No choice of quotient on an overlap changes its reduction. -/
theorem exists_divided_difference_cocycle
    (red : M ⟶ (Scheme.Modules.pushforward i).obj L)
    (s : ∀ a, Γ(M, U a))
    (hcompat : ∀ a b, diff (fun c => i ⁻¹ᵁ U c)
      (fun c => red.app (U c) (s c)) a b = 0)
    (hpair : ∀ a b, ExactSectionReductionByTwo (red.app (U a ⊓ U b)))
    (htriple : ∀ a b c, ExactSectionReductionByTwo (red.app (U a ⊓ U b ⊓ U c))) :
    ∃ divided : ∀ a b, Γ(M, U a ⊓ U b),
      (∀ a b, diff U s a b = (2 : ℕ) • divided a b) ∧
      Cocycle (fun c => i ⁻¹ᵁ U c) L (fun a b => red.app (U a ⊓ U b) (divided a b)) := by
  have hdiv (a b : J) : ∃ t : (sections (U a ⊓ U b)).obj M, diff U s a b = (2 : ℕ) • t := by
    apply ((hpair a b).1 _).mp
    exact (reduce_diff_lifted red s a b).trans (hcompat a b)
  choose divided hdivided using hdiv
  refine ⟨divided, hdivided, ?_⟩
  change Cocycle U ((Scheme.Modules.pushforward i).obj L) (mapCocycle red divided)
  intro a b c
  dsimp only [mapCocycle]
  rw [res_map _ red, res_map _ red, res_map _ red, ← map_add]
  change ∀ a b c : J, ExactSectionReductionByTwo ((sections (U a ⊓ U b ⊓ U c)).map red) at htriple
  apply ((htriple a b c).2 _ _).mp
  simp only [nsmul_add, ← map_nsmul, ← hdivided]
  exact cocycle_diff s a b c

variable {k : Type u} [CommRing k] [CharP k 2] [PerfectRing k 2]

/-- On a genuine flat first Witt lift the section differences can be divided
by two on the lifted affine cover, and their reductions form a Čech cocycle.
The input frame condition is local on the specified affine intersections. -/
theorem exists_divided_difference_cocycle_of_witt_lift
    {p : Y ⟶ Spec (.of (TruncatedWittVector 2 2 k))} [Flat p] {p₀ : X ⟶ Spec (.of k)}
    (hp : IsPullback i p₀ p (Spec.map (CommRingCat.ofHom (wittTwoReduction k))))
    (red : M ⟶ (Scheme.Modules.pushforward i).obj L)
    (s : ∀ a, Γ(M, U a))
    (hcompat : ∀ a b, diff (fun c => i ⁻¹ᵁ U c)
      (fun c => red.app (U c) (s c)) a b = 0)
    (hframe : ∀ a W, IsAffineOpen W → W ≤ U a →
      ∃ e : Γ(M, W),
        Function.Bijective (fun x : Γ(Y, W) => x • e) ∧
        Function.Bijective (fun x : Γ(X, i ⁻¹ᵁ W) => x • fiberSection red W e))
    (hpair : ∀ a b, IsAffineOpen (U a ⊓ U b))
    (htriple : ∀ a b c, IsAffineOpen (U a ⊓ U b ⊓ U c)) :
    ∃ divided : ∀ a b, Γ(M, U a ⊓ U b),
      (∀ a b, diff U s a b = (2 : ℕ) • divided a b) ∧
      Cocycle (fun c => i ⁻¹ᵁ U c) L (fun a b => red.app (U a ⊓ U b) (divided a b)) := by
  have hexact (a : J) (W : Y.Opens) (hW : IsAffineOpen W) (ha : W ≤ U a) :
      ExactSectionReductionByTwo (red.app W) := by
    obtain ⟨e, he, hf⟩ := hframe a W hW ha
    exact exact_reduction_sections_in_frame red W e
      (exact_reduction_on_affine_witt_fibre hp W hW).1 he hf
  exact exists_divided_difference_cocycle red s hcompat
    (fun a b => hexact a _ (hpair a b) inf_le_left)
    (fun a b c => hexact a _ (htriple a b c) (inf_le_left.trans inf_le_left))

#print axioms exists_divided_difference_cocycle_of_witt_lift

end HartshorneC.WittCurve

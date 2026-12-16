module
public import HartshorneC.OddRamificationLocal

/-! The two fibre derivatives detect the ramification scheme on the
smooth locus of a coordinate pencil. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Hom IsLocalRing
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

theorem annihilator_of_fibre_derivatives (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    (e : Ω[B⁄R] ≃ₗ[B] B) (u v : A) :
    Ideal.span {e (KaehlerDifferential.D R B (algebraMap A B u)),
      e (KaehlerDifferential.D R B (algebraMap A B v))} ≤ Module.annihilator B Ω[B⁄A] := by
  have h (z : A) : e (KaehlerDifferential.D R B (algebraMap A B z)) ∈
      Module.annihilator B Ω[B⁄A] := by
    refine Module.mem_annihilator.mpr fun w => ?_
    obtain ⟨b,rfl⟩ := KaehlerDifferential.map_surjective R A B w
    let d := KaehlerDifferential.D R B (algebraMap A B z)
    have he : e d • b = e b • d := by
      apply e.injective
      simp only [map_smul, smul_eq_mul, mul_comm]
    rw [← map_smul, he, map_smul]
    simp [d, KaehlerDifferential.map_D]
  exact Ideal.span_le.mpr (by rintro _ (rfl|rfl); exact h u; exact h v)

theorem ramification_of_pencil (X Y : Scheme.{0}) (F : X ⟶ Y)
    (h : ∀ x : X, IsClosed ({x} : Set X) →
      let A := Y.presheaf.stalk (F x)
      let B := X.presheaf.stalk x
      letI : Algebra A B := (F.stalkMap x).hom.toAlgebra
      Subsingleton Ω[B⁄A] ∨
      ∃ (R : Type) (_ : CommRing R) (_ : Algebra R A) (_ : Algebra R B)
        (_ : IsScalarTower R A B) (e : Ω[B⁄R] ≃ₗ[B] B) (u v : A),
        maximalIdeal B ≤ Ideal.span {e (KaehlerDifferential.D R B (algebraMap A B u)),
          e (KaehlerDifferential.D R B (algebraMap A B v))}) :
    SimpleRamification F := by
  intro x hx
  let A := Y.presheaf.stalk (F x)
  let B := X.presheaf.stalk x
  let : Algebra A B := (F.stalkMap x).hom.toAlgebra
  rcases h x hx with hs | ⟨R,_,_,_,_,e,u,v,he⟩
  · exact fun _ _ => Module.mem_annihilator.mpr (fun _ => Subsingleton.elim _ _)
  · exact he.trans (annihilator_of_fibre_derivatives R A B e u v)

#print axioms ramification_of_pencil
end HartshorneC.OddSplit

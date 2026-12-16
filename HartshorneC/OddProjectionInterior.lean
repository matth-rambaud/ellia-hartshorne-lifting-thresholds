module
public import HartshorneC.OddProjectionSimple
public import HartshorneC.IncidenceOddProjectionChoose
open AlgebraicGeometry.Scheme.Hom Stacks.RelativeDifferentialStalkMap

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing
open Stacks.Bertini
open Stacks.ProjectiveFromSections Stacks.Ample Stacks.TwistPullbackPinned Stacks.SectionsToProjectiveSpace
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {X Y : Scheme.{0}} (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L]
private theorem coe_congr_chartFunctions
    {k V : Type} [Field k] [AddCommGroup V] [Module k V] {U : Scheme}
    {f f' : U ⟶ Spec (.of k)} (hf : f = f')
    (ψ : V →ₗ[k] globalSections k f U.unitModule) (v : V) :
    (show Γ(U, ⊤) from (hf ▸ ψ : V →ₗ[k] globalSections k f' U.unitModule) v) = ψ v := by
  subst f'
  rfl

theorem simpleAt_interior [IsProper f] [L.IsCoherent]
    (x₀ : X) (s₀ s₁ : Γ(L,⊤)) (U : X.Opens) (hU : U ≤ nvOpen L s₀)
    (g : U.toScheme ⟶ line (Spec (.of k))) [SmoothOfRelativeDimension 1 g]
    (hg : g = pencil f s₀ s₁ U hU) (hgp : U.ι ≫ f = g ≫ (line (Spec (.of k)) ↘ Spec (.of k)))
    (v w : (pointVanishingProjectionFamily f L x₀).V)
    (hs : GeneratesStalks (Fin.cons s₀ ![s₁,v.val,w.val] : Fin 4 → Γ(L,⊤)))
    (hcut : let p := line (Spec (.of k)) ↘ Spec (.of k)
            let ψ := hgp ▸ pointVanishingProjectionChartFunctions f L x₀ s₀ U hU
            let G := relativeDerivativeFamily g p ψ
            let C := G.divisor v
            let E := (G.divisor w).comap C.subschemeι
            SmoothOfRelativeDimension 0 (E.subschemeι ≫ C.subschemeι ≫ g ≫ p))
    (x : X) (hx : x ∈ U) :
    SimpleAt (projectionOfSections f (Fin.cons s₀ ![s₁,v.val,w.val]) hs) x := by
  let p := line (Spec (.of k)) ↘ Spec (.of k)
  let ψ := hgp ▸ pointVanishingProjectionChartFunctions f L x₀ s₀ U hU
  let G := relativeDerivativeFamily g p ψ
  let σ : Fin 4 → Γ(L,⊤) := Fin.cons s₀ ![s₁,v.val,w.val]
  let : IsInvertibleModule U.toScheme (relativeDifferentials g) := G.isInvertible
  have hd (u : G.V) : G.divisor u = AlgebraicGeometry.zeroScheme U.toScheme
      (relativeDifferentials g) ((universalRelativeDerivation g).d
        (ratioOn f s₀ (show (pointVanishingProjectionFamily f L x₀).V from u).val U hU)) := by
    change AlgebraicGeometry.zeroScheme U.toScheme (relativeDifferentials g)
      ((universalRelativeDerivation g).d (ψ u)) = _
    have he : (show Γ(U.toScheme,⊤) from ψ u) =
        pointVanishingProjectionChartFunctions f L x₀ s₀ U hU u :=
      coe_congr_chartFunctions hgp (pointVanishingProjectionChartFunctions f L x₀ s₀ U hU) u
    exact congrArg (fun t : Γ(U.toScheme,⊤) => AlgebraicGeometry.zeroScheme U.toScheme
      (relativeDifferentials g) ((universalRelativeDerivation g).d t)) he
  change SmoothOfRelativeDimension 0 (((G.divisor w).comap (G.divisor v).subschemeι).subschemeι ≫
    (G.divisor v).subschemeι ≫ g ≫ p) at hcut
  rw [hd,hd] at hcut
  exact simpleAt_projection_of_derivative_cut f σ hs U hU g hg hcut x hx
#print axioms simpleAt_interior
end HartshorneC.OddSplit

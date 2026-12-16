module

public import HartshorneC.PinchSurfaceCartier
public import StacksFrontier.AlgebraicGeometry.AmplePullbackPart1.TensorPowerTensor
public import StacksFrontier.AlgebraicGeometry.Divisors.IdealSheafPullbackComap

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.Divisors Stacks.ProjectiveCohomology Stacks.RelativeVeryAmple
open Stacks.AlgebraicGeometry.ProjMapTwistDegreeSection

namespace HartshorneC

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The ideal line bundle of a Cartier curve commutes with the Cartesian
specialization of the closed immersion. -/
def cartierIdealFibreIso {Z₀ X₀ Z X : Scheme} {i₀ : Z₀ ⟶ X₀} {u : X₀ ⟶ X}
    {i : Z ⟶ X} {v : Z₀ ⟶ Z} [IsClosedImmersion i] (h : IsPullback i₀ v u i)
    (hD : IsEffectiveCartierDivisor i.ker) (hD₀ : IsEffectiveCartierDivisor i₀.ker) :
    (Scheme.Modules.pullback u).obj (negativeTwist' i.ker) ≅ negativeTwist' i₀.ker := by
  haveI := hD
  have hp : IsPullbackDefined u i.ker := by
    change IsEffectiveCartierDivisor (i.ker.comap u)
    rwa [← cartier_ker_eq_comap h]
  exact pullbackIdealSheafComapIso u i.ker hp ≪≫
    eqToIso (congrArg negativeTwist' (cartier_ker_eq_comap h).symm)

/-- The pullback of `𝒪(D)` agrees with the sheaf of the special divisor in
a Cartesian square of closed immersions with Cartier defining ideals. -/
def cartierDivisorFibreIso {Z₀ X₀ Z X : Scheme} {i₀ : Z₀ ⟶ X₀} {u : X₀ ⟶ X}
    {i : Z ⟶ X} {v : Z₀ ⟶ Z} [IsClosedImmersion i] (h : IsPullback i₀ v u i)
    (hD : IsEffectiveCartierDivisor i.ker) (hD₀ : IsEffectiveCartierDivisor i₀.ker) :
    (Scheme.Modules.pullback u).obj (invertibleSheaf' i.ker) ≅ invertibleSheaf' i₀.ker := by
  haveI := hD
  haveI : IsPullbackDefined u i.ker := by
    change IsEffectiveCartierDivisor (i.ker.comap u)
    rwa [← cartier_ker_eq_comap h]
  exact invertibleSheafPullbackIso u i.ker ≪≫
    eqToIso (congrArg invertibleSheaf' (cartier_ker_eq_comap h).symm)

/-- An arbitrary integer twist on the embedded scheme commutes with a
surjective change of coefficients in the ambient projective space. -/
def integerTwistFibreIso {A K : Type} [CommRing A] [CommRing K] (red : A →+* K)
    (hred : Function.Surjective red) {X X₀ : Scheme}
    {i : X ⟶ polynomialP3 (.of A)} {i₀ : X₀ ⟶ polynomialP3 (.of K)} {u : X₀ ⟶ X}
    (h : u ≫ i = i₀ ≫ modRed red) (m : ℤ) :
    (Scheme.Modules.pullback u).obj
        ((Scheme.Modules.pullback i).obj (twistingSheaf (grading A) m)) ≅
      (Scheme.Modules.pullback i₀).obj (twistingSheaf (grading K) m) :=
  (Scheme.Modules.pullbackComp u i).app _ ≪≫
    (Scheme.Modules.pullbackCongr h).app _ ≪≫
    (Scheme.Modules.pullbackComp i₀ (modRed red)).symm.app _ ≪≫
    (Scheme.Modules.pullback i₀).mapIso (pullbackTwistIso (polyRed red)
      (irrelevant_le_map_polyGradedMap (Fin 4) red) (MvPolynomial.map_surjective red hred)
      (adjoin_degree_one A) m)

/-- The Cartier divisor sheaf with its hyperplane twist, `𝒪(D + mH)`. -/
abbrev twistedCartierSheaf {A : Type} [CommRing A] {X : Scheme}
    (i : X ⟶ polynomialP3 (.of A)) (D : X.IdealSheafData) (m : ℤ) : X.Modules :=
  Stacks.RelativeVeryAmple.tensorModules X (invertibleSheaf' D)
    ((Scheme.Modules.pullback i).obj (twistingSheaf (grading A) m))

/-- A twist of the dual of an invertible ideal is invertible. -/
theorem isInvertible_twistedCartierSheaf {A : Type} [CommRing A] {X : Scheme}
    (i : X ⟶ polynomialP3 (.of A)) (D : X.IdealSheafData) (m : ℤ)
    (hD : IsEffectiveCartierDivisor D) :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property (twistedCartierSheaf i D m) := by
  have := hD
  have : Stacks.Ample.IsInvertibleModule X (invertibleSheaf' D) := invertibleSheaf_isInvertible D
  have : Stacks.Ample.IsInvertibleModule (polynomialP3 (.of A)) (twistingSheaf (grading A) m) :=
    algebraicGeometry_isInvertible_twistingSheaf (grading A) (adjoin_degree_one A) m
  have : Stacks.Ample.IsInvertibleModule X
      ((Scheme.Modules.pullback i).obj (twistingSheaf (grading A) m)) :=
    Stacks.InvertiblePullback.isInvertibleModule_schemeModulesPullback i _
  exact Stacks.AmplePullbackPart1.isInvertibleModule_tensorModules X _ _

/-- On the lifted pair, the twisted Cartier sheaf reduces to the prescribed
special-fibre twisted Cartier sheaf, including in negative twist degrees. -/
def PairOnSurface.cartierTwistFibreIso {A K : Type} [CommRing A] [CommRing K]
    {red : A →+* K} (hred : Function.Surjective red) {C Y : Scheme}
    {i₀ : C ⟶ polynomialP3 (.of K)} {j : Y ⟶ polynomialP3 (.of A)} {u : C ⟶ Y} {d : ℕ}
    {a : grading K d} {b : grading A d} (P : PairOnSurface red i₀ j u a b)
    (hD : IsEffectiveCartierDivisor P.total.ker) (hD₀ : IsEffectiveCartierDivisor P.special.ker)
    (m : ℤ) :
    (Scheme.Modules.pullback P.vertical).obj
      (twistedCartierSheaf (projectiveHypersurfaceι b) P.total.ker m) ≅
    twistedCartierSheaf (projectiveHypersurfaceι a) P.special.ker m :=
  pullbackTensorModulesIso P.vertical _ _ ≪≫
    tensorModulesMapIso _ (cartierDivisorFibreIso P.curve_cart.flip hD hD₀)
      (integerTwistFibreIso red hred P.ambient_comm m)

/-- If the special curve represents `mH + A − B`, choose its known
identification with `𝒪(A − B)` after the twist by `−m`. The actual lifted
curve then supplies an invertible sheaf with that prescribed special fibre. -/
theorem PairOnSurface.exists_invertible_lift_of_twistedCartierIso
    {R k : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field k]
    {π : R} (hπ : Irreducible π) {n : ℕ} (hn : 0 < n) {ρ : R →+* k}
    (hρ : Function.Surjective ρ) (hr : ρ π = 0)
    {C Y : Scheme} {i₀ : C ⟶ polynomialP3 (.of k)}
    {j : Y ⟶ polynomialP3 (.of (Trunc π n))} [IsClosedImmersion j]
    [Flat (j ≫ projModelToSpec (Trunc π n) 3)] {u : C ⟶ Y} {d : ℕ}
    {a : grading k d} {b : grading (Trunc π n) d}
    (P : PairOnSurface (truncRed ρ hr hn) i₀ j u a b) [Flat (surfaceMap b)]
    (hD₀ : IsEffectiveCartierDivisor P.special.ker) (m : ℤ)
    (L₀ : (projectiveHypersurface a).Modules)
    (e : twistedCartierSheaf (projectiveHypersurfaceι a) P.special.ker m ≅ L₀) :
    ∃ L : (projectiveHypersurface b).Modules,
      SheafOfModules.IsInvertible (projectiveHypersurface b).presheaf
        (projectiveHypersurface b).ringCatSheaf.property L ∧
      Nonempty ((Scheme.Modules.pullback P.vertical).obj L ≅ L₀) := by
  have hD : IsEffectiveCartierDivisor P.total.ker := (P.relativeCartier hπ hn hρ hr hD₀).1
  exact ⟨_, isInvertible_twistedCartierSheaf (projectiveHypersurfaceι b) _ m hD,
    ⟨P.cartierTwistFibreIso (truncRed_surjective hρ hr hn) hD hD₀ m ≪≫ e⟩⟩

#print axioms PairOnSurface.exists_invertible_lift_of_twistedCartierIso

end HartshorneC

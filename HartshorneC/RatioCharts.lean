module

public import HartshorneC.RatioTriangle
public import HartshorneC.CechVanishing

/-! Local equations on an open cover of a fixed thickening. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry Opposite HartshorneC.Cech

namespace HartshorneC.Ratios

universe u

variable {S T : Scheme.{u}} {J : Type u}

abbrev restrict {U V : T.Opens} (h : U ≤ V) : Γ(T, V) →+* Γ(T, U) :=
  (T.presheaf.map (homOfLE h).op).hom

abbrev red (g : S ⟶ T) (U : T.Opens) := (g.app U).hom

abbrev part (g : S ⟶ T) (V : J → T.Opens) (i : J) := g ⁻¹ᵁ V i

theorem restrict_restrict {U V W : T.Opens} (h : U ≤ V) (k : V ≤ W) (s : Γ(T, W)) :
    restrict h (restrict k s) = restrict (h.trans k) s := by
  change (T.presheaf.map (homOfLE k).op ≫ T.presheaf.map (homOfLE h).op) s = _
  rw [← Functor.map_comp]
  rfl

theorem restrict_red (g : S ⟶ T) {U V : T.Opens} (h : U ≤ V) (s : Γ(T, V)) :
    restrict (g.preimage_mono h) (red g V s) = red g U (restrict h s) :=
  congrArg (fun f : Γ(T,V) ⟶ Γ(S,g ⁻¹ᵁ U) => f s) (g.naturality (homOfLE h).op).symm

variable (g : S ⟶ T) (V : J → T.Opens)

/-- Parameters on charts which are independent of the order being lifted. -/
structure Atlas (r : ℕ) where
  cover : ⊤ ≤ iSup (part g V)
  t : ∀ U : T.Opens, Γ(T, U)
  t_res : ∀ {U W : T.Opens} (h : U ≤ W), restrict h (t W) = t U
  zero : ∀ U, red g U (t U) = 0
  nil : ∀ U, IsNilpotent (t U)
  onto : ∀ i, Function.Surjective (red g (V i))
  ker : ∀ i, RingHom.ker (red g (V i)) = Ideal.span {t (V i)}
  ker₂ : ∀ i j, RingHom.ker (red g (V i ⊓ V j)) = Ideal.span {t (V i ⊓ V j)}
  cancel : ∀ i j k, let U := V i ⊓ V j ⊓ V k
    ∀ l ≤ 2*r, ∀ b, t U ^ l * b = 0 → red g U b = 0
  e : ∀ i j, Γ(T, V i ⊓ V j)
  e_unit : ∀ i j, IsUnit (e i j)
  e_trans : ∀ i j k, let U := V i ⊓ V j ⊓ V k
    restrict (show U ≤ V i ⊓ V k from le_inf (inf_le_left.trans inf_le_left) inf_le_right) (e i k) =
    restrict (show U ≤ V i ⊓ V j from inf_le_left) (e i j) *
    restrict (show U ≤ V j ⊓ V k from le_inf (inf_le_left.trans inf_le_right) inf_le_right) (e j k)
  W : ∀ i j, Γ(S, g ⁻¹ᵁ (V i ⊓ V j))
  x₀ : ∀ i, Γ(S, g ⁻¹ᵁ V i)
  y₀ : ∀ i, Γ(S, g ⁻¹ᵁ V i)
  regular : ∀ i (U : T.Opens) (h : U ≤ V i),
    IsLeftRegular (restrict (g.preimage_mono h) (x₀ i)) ∧
    IsLeftRegular (restrict (g.preimage_mono h) (y₀ i))
  transverse : ∀ i j, let U := V i ⊓ V j
    ∀ x y, red g U x = restrict (g.preimage_mono inf_le_right) (x₀ j) →
      red g U y = restrict (g.preimage_mono inf_le_right) (y₀ j) → Transverse (t U) x y

variable {g V} {r : ℕ} (H : Atlas g V r)

/-- A pair of local equations to precision m. Only the transitions
of the given bundle have to satisfy a cocycle identity on the lift. -/
structure Stage (m : ℕ) where
  x : ∀ i, Γ(T, V i)
  y : ∀ i, Γ(T, V i)
  hx : ∀ i, red g (V i) (x i) = H.x₀ i
  hy : ∀ i, red g (V i) (y i) = H.y₀ i
  v : ∀ i j, Γ(T, V i ⊓ V j)
  a : ∀ i j, Γ(T, V i ⊓ V j)
  b : ∀ i j, Γ(T, V i ⊓ V j)
  change : ∀ i j, Change (H.t (V i ⊓ V j)^m) (H.e i j) (v i j)
    (restrict inf_le_left (x i)) (restrict inf_le_left (y i))
    (restrict inf_le_right (x j)) (restrict inf_le_right (y j)) (a i j) (b i j)
  weight : ∀ i j, red g (V i ⊓ V j) (v i j ^ 2 * H.e i j) = H.W i j

/-- Trivializations of the sheaf of poles compatible with the equations. -/
structure PoleFrame (n : ℕ) (M : S.Modules) where
  coord : ∀ (i : J) {U : T.Opens} (_ : U ≤ V i),
    (sections (g ⁻¹ᵁ U)).obj M ≃+ Γ(S, g ⁻¹ᵁ U)
  nat : ∀ i {U U' : T.Opens} (h : U ≤ U') (l : U' ≤ V i) s,
    coord i (h.trans l) ((res (g.preimage_mono h)).app M s) =
      restrict (g.preimage_mono h) (coord i l s)
  trans : ∀ i j {U : T.Opens} (h : U ≤ V i ⊓ V j) s,
    coord j (h.trans inf_le_right) s =
      restrict (g.preimage_mono h) (H.W i j)^n * coord i (h.trans inf_le_left) s

end HartshorneC.Ratios

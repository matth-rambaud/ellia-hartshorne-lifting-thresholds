module

public import HartshorneC.RatioCharts

/-! The cleared discrepancy is a Čech cocycle with coefficients
in the first or the second sheaf of poles. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry HartshorneC.Cech

namespace HartshorneC.Ratios

universe u

variable {S T : Scheme.{u}} {J : Type u} {g : S ⟶ T} {V : J → T.Opens}
    {r m n : ℕ} {H : Atlas g V r} {M : S.Modules}
    (P : Stage H m) (F : PoleFrame H n M)

/-- Write the reduced coefficient in the second open's frame. -/
def PoleFrame.cochain (F : PoleFrame H n M) (c : ∀ i j, Γ(S, g ⁻¹ᵁ (V i ⊓ V j)))
    (i j : J) : (sections (part g V i ⊓ part g V j)).obj M :=
  (F.coord j (U := V i ⊓ V j) inf_le_right).symm (c i j)

theorem PoleFrame.cocycle (c : ∀ i j, Γ(S, g ⁻¹ᵁ (V i ⊓ V j)))
    (hc : ∀ i j k, let U := V i ⊓ V j ⊓ V k
      let h₁ : U ≤ V i ⊓ V j := inf_le_left
      let h₂ : U ≤ V j ⊓ V k := le_inf (inf_le_left.trans inf_le_right) inf_le_right
      let h₃ : U ≤ V i ⊓ V k := le_inf (inf_le_left.trans inf_le_left) inf_le_right
      restrict (g.preimage_mono h₂) (H.W j k) ^ n *
        restrict (g.preimage_mono h₁) (c i j) + restrict (g.preimage_mono h₂) (c j k) =
        restrict (g.preimage_mono h₃) (c i k)) :
    Cocycle (part g V) M (F.cochain c) := by
  intro i j k
  let U := V i ⊓ V j ⊓ V k
  let h₁ : U ≤ V i ⊓ V j := inf_le_left
  let h₂ : U ≤ V j ⊓ V k := le_inf (inf_le_left.trans inf_le_right) inf_le_right
  let h₃ : U ≤ V i ⊓ V k := le_inf (inf_le_left.trans inf_le_left) inf_le_right
  let q := F.cochain c
  apply (F.coord k (U := U) inf_le_right).injective
  change F.coord k (U := U) inf_le_right
    ((res (g.preimage_mono h₁)).app M (q i j) +
      (res (g.preimage_mono h₂)).app M (q j k)) =
    F.coord k (U := U) inf_le_right ((res (g.preimage_mono h₃)).app M (q i k))
  erw [map_add, F.trans j k h₂, F.nat j h₁ inf_le_right, F.nat k h₂ inf_le_right,
    F.nat k h₃ inf_le_right]
  simpa only [q, PoleFrame.cochain, AddEquiv.apply_symm_apply] using hc i j k

theorem PoleFrame.diff_coord (F : PoleFrame H n M) (s : ∀ i, (sections (part g V i)).obj M)
    (i j : J) :
    F.coord j (U := V i ⊓ V j) inf_le_right (diff (part g V) s i j) =
      H.W i j ^ n * restrict (g.preimage_mono (inf_le_left : V i ⊓ V j ≤ V i))
        (F.coord i le_rfl (s i)) -
      restrict (g.preimage_mono (inf_le_right : V i ⊓ V j ≤ V j)) (F.coord j le_rfl (s j)) := by
  let h₁ : V i ⊓ V j ≤ V i := inf_le_left
  let h₂ : V i ⊓ V j ≤ V j := inf_le_right
  change F.coord j h₂ ((res (g.preimage_mono h₁)).app M (s i) -
    (res (g.preimage_mono h₂)).app M (s j)) = _
  erw [map_sub, F.trans i j (le_refl _), F.nat i h₁ le_rfl, F.nat j h₂ le_rfl]
  have hid : ∀ r : Γ(S,g ⁻¹ᵁ (V i ⊓ V j)), restrict (le_refl _) r = r := by
    intro r
    change (S.presheaf.map (𝟙 (Opposite.op (g ⁻¹ᵁ (V i ⊓ V j))))) r = r
    erw [S.presheaf.map_id]
    rfl
  rw [hid]

def Stage.Coefficients (P : Stage H m) (l n : ℕ) (u : ∀ i, Γ(T, V i))
    (c : ∀ i j, Γ(S, g ⁻¹ᵁ (V i ⊓ V j))) : Prop :=
  ∀ i j, let U := V i ⊓ V j
    Digit (red g U) (H.t U ^ m) (H.t U ^ l) (H.e i j)
      (restrict inf_le_left (P.x i)) (restrict inf_le_left (P.y i)) (restrict inf_le_left (u i))
      (restrict inf_le_right (P.x j)) (restrict inf_le_right (P.y j)) (restrict inf_le_right (u j)) n (c i j)

theorem Stage.Coefficients.res {P : Stage H m} {l : ℕ} {u : ∀ i, Γ(T, V i)}
    {c : ∀ i j, Γ(S, g ⁻¹ᵁ (V i ⊓ V j))} (hc : P.Coefficients l n u c)
    (i j : J) {U : T.Opens} (h : U ≤ V i ⊓ V j) :
    Digit (red g U) (H.t U ^ m) (H.t U ^ l) (restrict h (H.e i j))
      (restrict (h.trans inf_le_left) (P.x i)) (restrict (h.trans inf_le_left) (P.y i))
      (restrict (h.trans inf_le_left) (u i)) (restrict (h.trans inf_le_right) (P.x j))
      (restrict (h.trans inf_le_right) (P.y j)) (restrict (h.trans inf_le_right) (u j))
      n (restrict (g.preimage_mono h) (c i j)) := by
  simpa only [map_pow, H.t_res, restrict_restrict] using
    (hc i j).map (restrict h) (restrict (g.preimage_mono h)) (red g U) (restrict_red g h)

theorem Stage.regular (P : Stage H m) (i : J) {U : T.Opens} (h : U ≤ V i) :
    IsLeftRegular (red g U (restrict h (P.y i) ^ 2)) ∧
    IsLeftRegular (red g U (restrict h (P.x i) * restrict h (P.y i))) := by
  obtain ⟨hx,hy⟩ := H.regular i U h
  rw [map_pow, map_mul, ← restrict_red, ← restrict_red, P.hx, P.hy]
  exact ⟨hy.pow _, hx.mul hy⟩

theorem Stage.Coefficients.cocycle {P : Stage H m} {l : ℕ} {u : ∀ i, Γ(T, V i)}
    {c : ∀ i j, Γ(S, g ⁻¹ᵁ (V i ⊓ V j))} (hc : P.Coefficients l n u c)
    (F : PoleFrame H n M) (hm : 0 < m) (hl : m+l ≤ 2*r) :
    Cocycle (part g V) M (F.cochain c) := by
  apply F.cocycle
  intro i j k U h₁ h₂ h₃
  have hd := hc.res i k h₃
  rw [H.e_trans i j k] at hd
  have hg := (P.change j k).map (restrict h₂)
  rw [map_pow, H.t_res, restrict_restrict, restrict_restrict, restrict_restrict, restrict_restrict] at hg
  have hz : red g U (H.t U ^ m) = 0 := by rw [map_pow, H.zero, zero_pow hm.ne']
  have hk : ∀ t, H.t U ^ m * H.t U ^ l * t = 0 → red g U t = 0 := by
    rw [← pow_add]
    exact H.cancel i j k _ hl
  have hw : restrict (g.preimage_mono h₂) (H.W j k) =
      red g U (restrict h₂ (P.v j k) ^ 2 * restrict h₂ (H.e j k)) := by
    rw [← P.weight j k, restrict_red g h₂, map_mul (restrict h₂), map_pow (restrict h₂)]
  rw [hw]
  exact (hc.res i j h₁).triangle (hc.res j k h₂) hd hg hz hk
    (P.regular i (h₁.trans inf_le_left)).1 (P.regular j (h₁.trans inf_le_right)).1
    (P.regular k (h₂.trans inf_le_right)).2

end HartshorneC.Ratios

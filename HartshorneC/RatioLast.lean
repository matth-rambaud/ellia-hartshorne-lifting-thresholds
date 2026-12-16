module

public import HartshorneC.RatioCorrections
public import HartshorneC.NodeDuality

/-! Interpretation of the last discrepancy on both branches. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry HartshorneC.Cech
open HartshorneC.BranchSheaf Stacks.Duality

namespace HartshorneC.Ratios

universe u

variable {S T : Scheme.{u}} {J : Type u} {g : S ⟶ T} {V : J → T.Opens}
    {r m : ℕ} {H : Atlas g V r} {A B M : S.Modules}

/-- The two inclusions in the double-pole frame, and the radical
test on each chart. -/
structure BranchCharts (F : PoleFrame H 2 M) (a : A ⟶ M) (b : B ⟶ M) : Prop where
  left : ∀ i j (s : (sections (part g V i ⊓ part g V j)).obj M),
    restrict (g.preimage_mono (inf_le_right : V i ⊓ V j ≤ V j)) (H.x₀ j) ∣
      F.coord j (U := V i ⊓ V j) inf_le_right s →
    ∃ r, (sections _).map a r = s
  right : ∀ i j (s : (sections (part g V i ⊓ part g V j)).obj M),
    restrict (g.preimage_mono (inf_le_right : V i ⊓ V j ≤ V j)) (H.y₀ j) ∣
      F.coord j (U := V i ⊓ V j) inf_le_right s →
    ∃ r, (sections _).map b r = s
  radical : ∀ i (u : Γ(S,g ⁻¹ᵁ V i)),
    (sections (part g V i)).map (toNodes a b) ((F.coord i le_rfl).symm (-(u^2))) = 0 →
    u ∈ Ideal.span ({H.x₀ i, H.y₀ i} : Set Γ(S,g ⁻¹ᵁ V i))

def PoleFrame.squares (F : PoleFrame H 2 M) (u : ∀ i, Γ(T, V i)) (i : J) :
    (sections (part g V i)).obj M :=
  (F.coord i le_rfl).symm (-(red g _ (u i))^2)

theorem PoleFrame.diff_squares (F : PoleFrame H 2 M) (P : Stage H m)
    (u : ∀ i, Γ(T, V i)) (i j : J) :
    let U := V i ⊓ V j
    F.coord j (U := U) inf_le_right (diff (part g V) (F.squares u) i j) =
      -(red g U (P.v i j^2 * H.e i j) * red g U (restrict inf_le_left (u i)))^2 -
      (-(red g U (restrict inf_le_right (u j)))^2) := by
  intro U
  rw [F.diff_coord]
  simp only [squares, AddEquiv.apply_symm_apply, map_neg, map_pow, mul_pow, mul_neg]
  erw [restrict_red g (inf_le_left : V i ⊓ V j ≤ V i),
    restrict_red g (inf_le_right : V i ⊓ V j ≤ V j), P.weight]

theorem Stage.final_coefficients (P : Stage H m) (F : PoleFrame H 2 M)
    (hm : 0 < m) (hr : m ≤ r) {u : ∀ i, Γ(T, V i)} (h : P.Precision m u)
    {a : A ⟶ M} {b : B ⟶ M} (E : BranchCharts F a b) :
    ∃ c : ∀ i j, (sections (part g V i ⊓ part g V j)).obj M,
      Cocycle (part g V) M c ∧
      (∀ i j, ∃ t, (sections _).map a t = c i j) ∧
      (∀ i j, ∃ t, (sections _).map b t = c i j - diff (part g V) (F.squares u) i j) := by
  unfold Precision at h
  choose v hv using h
  have hd := fun i j => (P.change i j).last_digit (red g (V i ⊓ V j))
    (by rw [map_pow, H.zero, zero_pow hm.ne']) _ _ _ (hv i j)
  choose q c hq hc hx hy using hd
  have hd' : P.Coefficients m 2 u c := by
    intro i j U
    exact ⟨q i j, by simpa only [pow_two] using hq i j, hc i j⟩
  refine ⟨F.cochain c, hd'.cocycle F hm (by omega), fun i j => E.left i j _ ?_,
    fun i j => E.right i j _ ?_⟩
  · rw [← P.hx, restrict_red g (inf_le_right : V i ⊓ V j ≤ V j)]
    simpa only [PoleFrame.cochain, AddEquiv.apply_symm_apply] using hx i j
  · erw [← P.hy, restrict_red g (inf_le_right : V i ⊓ V j ≤ V j), map_sub,
      F.diff_squares P]
    simpa only [PoleFrame.cochain, AddEquiv.apply_symm_apply] using hy i j

attribute [local instance] ModuleCat.hasDerivedCategory AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable {k : Type u} [Field k] [Nonempty S] (f : S ⟶ Spec (.of k)) [IsProper f]
    [SmoothOfRelativeDimension 2 f] {a : A ⟶ M} {b : B ⟶ M} [Mono a] [Mono b]
    [A.IsQuasicoherent] [B.IsQuasicoherent] [M.IsQuasicoherent]
    {ι : Type u} [Fintype ι] (point : ι → S) (frames : ∀ i, FramedNode f a b (point i))
    (hoff : ∀ p : S, (¬ ∃ i, point i = p) →
      IsIso ((stalkFunctor S p).map a) ∨ IsIso ((stalkFunctor S p).map b))
    (q : ∀ i, (stalkFunctor S (point i)).obj (dualizingModule f) ⟶
      ModuleCat.of (S.presheaf.stalk (point i)) (S.presheaf.stalk (point i)))
    (interpolate : Function.Surjective (pushoutEvaluation point frames q))

include hoff interpolate in
theorem Stage.split (P : Stage H m) (F : PoleFrame H 2 M)
    (E : BranchCharts F a b) (hm : 0 < m) (hr : m ≤ r)
    {u : ∀ i, Γ(T, V i)} (h : P.Precision m u) :
    ∀ i, ∃ x y, H.t (V i) ∣ u i - (x*P.y i + y*P.x i) := by
  obtain ⟨c,hc,ha,hb⟩ := P.final_coefficients F hm hr h E
  have ht := node_criterion f point frames hoff q interpolate _ H.cover c hc (F.squares u) ha hb
  intro i
  apply correction_in_span _ (H.onto i) _ _ _ _ (H.ker i)
  rw [P.hx, P.hy]
  exact E.radical i _ (ht i)

end HartshorneC.Ratios

module

public import HartshorneC.RatioCech

/-! Solving the lower-order equations on the original scheme.
Only the vanishing for the first pole sheaf is used here. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry HartshorneC.Cech

namespace HartshorneC.Ratios

universe u

variable {S T : Scheme.{u}} {J : Type u} {g : S ⟶ T} {V : J → T.Opens}
    {r m : ℕ} {H : Atlas g V r} {M : S.Modules}
    (P : Stage H m) (F : PoleFrame H 1 M)

theorem PoleFrame.lift_diff [HasExt.{u} S.Modules] (F : PoleFrame H 1 M)
    (hv : Subsingleton (Ext.{u} S.unitModule M 1))
    (c : ∀ i j, Γ(T, V i ⊓ V j)) (v : ∀ i j, Γ(T, V i ⊓ V j))
    (hw : ∀ i j, red g (V i ⊓ V j) (v i j ^ 2 * H.e i j) = H.W i j)
    (hc : Cocycle (part g V) M (F.cochain (fun i j => red g _ (c i j)))) :
    ∃ w : ∀ i, Γ(T, V i), ∀ i j,
      H.t (V i ⊓ V j) ∣ c i j - (v i j^2 * H.e i j * restrict inf_le_left (w i) -
        restrict inf_le_right (w j)) := by
  obtain ⟨s, hs⟩ := exists_correction_of_ext_one _ H.cover hv _ hc
  choose w hw' using fun i => H.onto i (F.coord i le_rfl (s i))
  refine ⟨w, fun i j => Ideal.mem_span_singleton.mp ?_⟩
  rw [← H.ker₂, RingHom.mem_ker, map_sub, sub_eq_zero, map_sub, map_mul, hw,
    ← restrict_red g (inf_le_left : V i ⊓ V j ≤ V i),
    ← restrict_red g (inf_le_right : V i ⊓ V j ≤ V j), hw', hw']
  have hf := F.diff_coord s i j
  erw [hs, pow_one] at hf
  exact (AddEquiv.apply_symm_apply _ _).symm.trans hf

def Stage.err (P : Stage H m) (u : ∀ i, Γ(T, V i)) (i j : J) : Γ(T, V i ⊓ V j) :=
  error (H.e i j) (P.v i j) (restrict inf_le_right (P.x j)) (restrict inf_le_right (P.y j))
    (P.a i j) (P.b i j) (restrict inf_le_left (u i)) (restrict inf_le_right (u j))

def Stage.Precision (P : Stage H m) (l : ℕ) (u : ∀ i, Γ(T, V i)) : Prop :=
  ∀ i j, H.t (V i ⊓ V j)^l ∣ P.err u i j

theorem Stage.early (P : Stage H m) {l : ℕ} (hl : l < m) (u : ∀ i, Γ(T, V i))
    (c : ∀ i j, Γ(T, V i ⊓ V j)) (hc : ∀ i j, P.err u i j = H.t (V i ⊓ V j)^l * c i j) :
    P.Coefficients l 1 u (fun i j => red g _ (c i j)) := by
  intro i j U
  have hz : ∃ t, H.t U ^ m = H.t U ^ l * t ∧ red g U t = 0 := by
    refine ⟨H.t U ^ (m-l), by rw [← pow_add, Nat.add_sub_of_le hl.le], ?_⟩
    rw [map_pow, H.zero, zero_pow (by omega)]
  obtain ⟨q,hq,hr⟩ := (P.change i j).early_digit (red g U) _ _ _ _ hz (hc i j)
  exact ⟨q, hq, by rw [pow_one]; exact hr⟩

theorem Stage.corrections [HasExt.{u} S.Modules] (P : Stage H m)
    (F : PoleFrame H 1 M) (hv : Subsingleton (Ext.{u} S.unitModule M 1))
    (hm : 0 < m) (hr : m ≤ r) (l : ℕ) (hl : l ≤ m) :
    ∃ u, P.Precision l u := by
  induction l with
  | zero =>
    exact ⟨fun _ => 0, fun i j => by rw [pow_zero]; exact one_dvd _⟩
  | succ l ih =>
    obtain ⟨u,hu⟩ := ih (by omega)
    unfold Precision at hu
    choose c hc using hu
    have Hc := (P.early (show l < m by omega) u c hc).cocycle F hm (by omega)
    obtain ⟨w,hw⟩ := F.lift_diff hv c P.v P.weight Hc
    refine ⟨fun i => u i - H.t (V i)^l * w i, fun i j => ?_⟩
    unfold err
    rw [pow_succ, map_sub, map_mul, map_pow, H.t_res, map_sub, map_mul, map_pow, H.t_res]
    exact add_digit _ _ _ _ _ _ _ _ _ _ _ _ _ (hc i j) (hw i j)

end HartshorneC.Ratios

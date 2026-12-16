module

public import HartshorneC.RatioLast

/-! Simultaneous recovery of both Cartier equations one order at a time. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry HartshorneC.Cech
open HartshorneC.BranchSheaf Stacks.Duality

namespace HartshorneC.Ratios

universe u

variable {S T : Scheme.{u}} {J : Type u} {g : S ⟶ T} {V : J → T.Opens}
    {r m : ℕ} {H : Atlas g V r} {A B M N : S.Modules}

/-- The next stage can use the same cover, ambient equations
and transition data on the special fibre. -/
theorem Stage.next (P : Stage H m) (hm : 0 < m) {u : ∀ i, Γ(T, V i)}
    (h : P.Precision m u) (hs : ∀ i, ∃ x y, H.t (V i) ∣ u i - (x*P.y i + y*P.x i)) :
    Nonempty (Stage H (m+1)) := by
  choose x y hxy using hs
  let X := fun i => P.x i + H.t (V i)^m*x i
  let Y := fun i => P.y i - H.t (V i)^m*y i
  have ht : ∀ i j, let U := V i ⊓ V j
      ∃ (w a b : Γ(T, U)), Change (H.t U^(m+1)) (H.e i j) w
        (restrict inf_le_left (X i)) (restrict inf_le_left (Y i))
        (restrict inf_le_right (X j)) (restrict inf_le_right (Y j)) a b ∧
        red g U (w^2*H.e i j) = H.W i j := by
    intro i j U
    let l : U ≤ V i := inf_le_left
    let f : U ≤ V j := inf_le_right
    have hu : ∀ i (l : U ≤ V i), H.t U ∣ restrict l (u i) -
        (restrict l (x i)*restrict l (P.y i) + restrict l (y i)*restrict l (P.x i)) := by
      intro i l
      simpa only [map_sub, map_mul, map_add, H.t_res] using map_dvd (restrict l) (hxy i)
    have hc := P.change i j
    have hr := H.transverse i j (restrict f (P.x j)) (restrict f (P.y j))
      (by rw [← restrict_red, P.hx]) (by rw [← restrict_red, P.hy])
    obtain ⟨w, hw, ⟨s, hs⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩ :=
      raise_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm (H.nil U) hc.unit hr
        hc.fst hc.snd (h i j) (hu i l) (hu j f)
    refine ⟨w,a,b, ⟨hw, ?_, ?_⟩, ?_⟩
    · simp only [X, map_add, map_mul, map_pow, H.t_res]
      exact sub_eq_iff_eq_add'.mp ha
    · simp only [Y, map_sub, map_mul, map_pow, H.t_res]
      exact sub_eq_iff_eq_add'.mp hb
    · have he : red g U w = red g U (P.v i j) := by
        simpa only [map_sub, map_mul, map_pow, H.zero, zero_pow hm.ne', zero_mul, sub_eq_zero]
          using congrArg (red g U) hs
      rw [← P.weight i j, map_mul, map_pow, he, map_mul, map_pow]
  choose w a b hl hw using ht
  exact ⟨⟨X,Y,fun i => by simp only [X, map_add, map_mul, map_pow, H.zero,
    zero_pow hm.ne', zero_mul, add_zero, P.hx],
    fun i => by simp only [Y, map_sub, map_mul, map_pow, H.zero,
      zero_pow hm.ne', zero_mul, sub_zero, P.hy], w,a,b,hl,hw⟩⟩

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
theorem recover_equations
    (F : PoleFrame H 1 N) (G : PoleFrame H 2 M) (E : BranchCharts G a b)
    (hv : Subsingleton (Ext.{u} S.unitModule N 1)) (init : Nonempty (Stage H 1)) :
    Nonempty (Stage H (r+1)) := by
  suffices hs : ∀ l ≤ r, Nonempty (Stage H (l+1)) from hs r le_rfl
  intro l hl
  induction l with
  | zero => exact init
  | succ l ih =>
    obtain ⟨P⟩ := ih (by omega)
    obtain ⟨u,hu⟩ := P.corrections F hv (Nat.succ_pos l) hl (l+1) le_rfl
    exact P.next (Nat.succ_pos l) hu
      (Stage.split f point frames hoff q interpolate P G E (Nat.succ_pos l) hl hu)

end HartshorneC.Ratios

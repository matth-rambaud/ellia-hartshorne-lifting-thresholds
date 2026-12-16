module

public import HartshorneC.Skew
public import HartshorneC.IncidenceRealizationScalars
public import HartshorneC.IncidenceRealizationLift

/-! The two families of lines that encode the characteristic. -/

@[expose] public section

namespace HartshorneC

open scoped Matrix
open LineFrame

variable {p : ℕ} {k K R : Type*} [Field k] [Field K] [CommRing R] {ι : ZMod p →+* k}

/-- Affine grid together with the scalars separating all the graph lines. -/
structure Configuration (ι : ZMod p →+* k) extends AffinePrimeGrid ι where
  scale : PrimeLine p → k
  scale_ne : ∀ L, scale L ≠ 0
  scale_inj : Function.Injective scale
  diagonal_inj : Function.Injective (fun L => scale L * slope L)

theorem exists_configuration [Infinite k] [NeZero p] [CharP k p] :
    Nonempty (Configuration (ZMod.castHom (dvd_refl p) k)) := by
  obtain ⟨A⟩ := exists_affinePrimeGrid_of_char (K := k) (p := p)
  obtain ⟨s, hn, hi, hd⟩ := A.exists_graph_scalars
  exact ⟨⟨A, s, hn, hi, hd⟩⟩

namespace Configuration

variable (A : Configuration ι)

def leftLine : Option (PrimePoint p) → LineFrame k
  | none => star
  | some i => LineFrame.join (A.chart.x i) (A.chart.y i)

def rightLine : Bool ⊕ PrimeLine p → LineFrame k
  | .inl false => axisU
  | .inl true => axisV
  | .inr L => graph (A.scale L * A.slope L) (A.scale L * A.intercept L) 0 (A.scale L)

theorem left_skew : Pairwise (fun i j => skew (A.leftLine i) (A.leftLine j)) := by
  rintro (_|i) (_|j) h
  · exact (h rfl).elim
  · exact skew_star_join _ _
  · exact (skew_star_join _ _).symm
  · have hij : i ≠ j := fun he => h (congrArg some he)
    exact skew_join (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (A.chart.x_injective.ne hij)))
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (A.chart.y_injective.ne hij)))

theorem right_skew : Pairwise (fun i j => skew (A.rightLine i) (A.rightLine j)) := by
  have hc (L) : IsUnit (A.scale L * A.slope L) :=
    isUnit_iff_ne_zero.mpr (mul_ne_zero (A.scale_ne L) (A.slope_ne_zero L))
  have hg (L) := isUnit_iff_ne_zero.mpr (A.scale_ne L)
  rintro (a|L) (b|M) h
  · cases a <;> cases b
    · exact (h rfl).elim
    · exact skew_axes
    · exact skew_axes.symm
    · exact (h rfl).elim
  · cases a
    · exact (skew_graph_axisU (hc M) (hg M)).symm
    · exact (skew_graph_axisV _ _ _ _).symm
  · cases b
    · exact skew_graph_axisU (hc L) (hg L)
    · exact skew_graph_axisV _ _ _ _
  · have hLM : L ≠ M := fun he => h (congrArg Sum.inr he)
    exact skew_graph (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (A.diagonal_inj.ne hLM)))
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (A.scale_inj.ne hLM)))

def edge (ι : ZMod p →+* k) : Option (PrimePoint p) → Bool ⊕ PrimeLine p → Prop
  | none, _ => True
  | some _, .inl _ => True
  | some i, .inr L =>
    (PrimeGrid.standard ι).toIncidenceGrid.markedLine L ⬝ᵥ
      (PrimeGrid.standard ι).toIncidenceGrid.markedPoint i = 0

theorem crosses_iff_edge (i : Option (PrimePoint p)) (L : Bool ⊕ PrimeLine p) :
    crosses (A.leftLine i) (A.rightLine L) ↔ edge ι i L := by
  rcases i with _|i <;> rcases L with b|L
  · cases b
    · exact iff_true_intro star_axes.1
    · exact iff_true_intro star_axes.2
  · exact iff_true_intro ((star_crosses_graph_iff _ _ _ _).mpr rfl)
  · cases b
    · exact iff_true_intro (join_axes _ _).1
    · exact iff_true_intro (join_axes _ _).2
  · exact (join_crosses_scaled_graph_iff _ _ _ _ _ (isUnit_iff_ne_zero.mpr
      (A.scale_ne L))).trans (A.toAffinePrimeGrid.incident_iff L i).symm

/-- After putting the two axes and the distinguished join in their original
positions, the other lines have the following form. No triangularity needs
to be assumed for the lifted graphs. -/
structure FramedLift (η : k →+* K) (red : R →+* K) where
  x : PrimePoint p → R
  y : PrimePoint p → R
  c : PrimeLine p → R
  d : PrimeLine p → R
  f : PrimeLine p → R
  g : PrimeLine p → R
  hx : ∀ i, red (x i) = η (A.chart.x i)
  hy : ∀ i, red (y i) = η (A.chart.y i)
  hc : ∀ L, red (c L) = η (A.scale L * A.slope L)
  hd : ∀ L, red (d L) = η (A.scale L * A.intercept L)
  hg : ∀ L, red (g L) = η (A.scale L)
  atStar : ∀ L, crosses star (graph (c L) (d L) (f L) (g L))
  atJoin : ∀ L i, edge ι (some i) (.inr L) →
    crosses (LineFrame.join (x i) (y i)) (graph (c L) (d L) (f L) (g L))

theorem FramedLift.forces_characteristic {A : Configuration ι}
    {η : k →+* K} {red : R →+* K} [IsLocalHom red] (D : A.FramedLift η red) :
    (p : R) = 0 := by
  have ug (L) : IsUnit (D.g L) := by
    apply (isUnit_map_iff red _).mp
    rw [D.hg]
    exact (isUnit_iff_ne_zero.mpr (A.scale_ne L)).map η
  let inv (L) : R := ↑(ug L).unit⁻¹
  have cancel (L) : red (inv L) * η (A.scale L) = 1 := by
    rw [← D.hg, ← map_mul, show inv L * D.g L = 1 from (ug L).unit.inv_val, map_one]
  apply A.toAffinePrimeGrid.forces_characteristic_of_affine_lift η red D.x D.y
    (fun L => inv L * D.c L) (fun L => inv L * D.d L) D.hx D.hy
  · intro L
    rw [map_mul, D.hc, map_mul, ← mul_assoc, cancel, one_mul]
  · intro L
    rw [map_mul, D.hd, map_mul, ← mul_assoc, cancel, one_mul]
  · intro L i hi
    exact affine_equation_of_crossings (ug L) (D.atStar L) (D.atJoin L i hi)

end Configuration
end HartshorneC

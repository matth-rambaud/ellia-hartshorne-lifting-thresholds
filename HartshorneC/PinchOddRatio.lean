module

public import HartshorneC.OddPencilChart

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HartshorneC.OddSplit

set_option backward.isDefEq.respectTransparency false

private abbrev ratioPlane (S : Scheme) := line (line S)
private abbrev ratioPlaneBase (S : Scheme) : ratioPlane S ⟶ S :=
  (line (line S) ↘ line S) ≫ (line S ↘ S)

private abbrev firstCoord (S : Scheme) : Γ(ratioPlane S, ⊤) :=
  (line (line S) ↘ line S).appTop (AffineSpace.coord S (0 : Fin 1))

private abbrev secondCoord (S : Scheme) : Γ(ratioPlane S, ⊤) :=
  AffineSpace.coord (line S) (0 : Fin 1)

private abbrev pairMap {X S : Scheme} (f : X ⟶ S) (a b : Γ(X, ⊤)) :=
  lineMap (lineMap f a) b

private theorem lineMap_appTop {X S : Scheme} (f : X ⟶ S) (a : Γ(X, ⊤)) (j : Fin 1) :
    (lineMap f a).appTop (AffineSpace.coord S j) = a :=
  AffineSpace.homOfVector_appTop_coord _ _ _

private theorem comp_lineMap {X Y S : Scheme} (q : X ⟶ Y) (f : Y ⟶ S) (a : Γ(Y, ⊤)) :
    q ≫ lineMap f a = lineMap (q ≫ f) (q.appTop a) :=
  AffineSpace.comp_homOfVector _ _ _

private theorem comp_pairMap {X Y S : Scheme} (q : X ⟶ Y) (f : Y ⟶ S) (a b : Γ(Y, ⊤)) :
    q ≫ pairMap f a b = pairMap (q ≫ f) (q.appTop a) (q.appTop b) := by
  rw [comp_lineMap, comp_lineMap]

private theorem pairMap_proj {X S : Scheme} (f : X ⟶ S) (a b : Γ(X, ⊤)) :
    pairMap f a b ≫ ratioPlaneBase S = f := by
  rw [← Category.assoc, lineMap_over, lineMap_over]

private theorem pairMap_first {X S : Scheme} (f : X ⟶ S) (a b : Γ(X, ⊤)) :
    (pairMap f a b).appTop (firstCoord S) = a := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, lineMap_over, lineMap_appTop]

private theorem pairMap_self (S : Scheme) :
    pairMap (ratioPlaneBase S) (firstCoord S) (secondCoord S) = 𝟙 _ := by
  apply AffineSpace.hom_ext
  · rw [lineMap_over, Category.id_comp]
    apply AffineSpace.hom_ext
    · simp [ratioPlaneBase]
    · intro j
      have hj : j = 0 := Subsingleton.elim _ _
      rw [hj, lineMap_appTop]
  · intro j
    have hj : j = 0 := Subsingleton.elim _ _
    rw [hj, Scheme.Hom.id_appTop, CommRingCat.id_apply, lineMap_appTop]

/-- On the locus where the second coordinate is a unit the coordinate
change `(r,b) ↦ (r*b,b)` is invertible. -/
theorem smooth_lineMap_of_ratio_etale_pair {k : Type} [Field k] {X : Scheme}
    (f : X ⟶ Spec (.of k)) (a b r : Γ(X, ⊤)) (hr : r * b = a) (hb : IsUnit b)
    [Etale (lineMap (lineMap f a) b)] : SmoothOfRelativeDimension 1 (lineMap f r) := by
  let S := Spec (.of k)
  let P := ratioPlane S
  let D : P.Opens := P.basicOpen (secondCoord S)
  let B : Γ(D.toScheme, ⊤) := D.ι.appTop (secondCoord S)
  let A : Γ(D.toScheme, ⊤) := D.ι.appTop (firstCoord S)
  let d := D.ι ≫ ratioPlaneBase S
  have hB : IsUnit B := by
    have he : D.toScheme.basicOpen (D.ι.appTop (secondCoord S)) = ⊤ := by
      rw [← Scheme.preimage_basicOpen_top, D.ι_preimage_self]
    refine D.toScheme.toRingedSpace.isUnit_of_isUnit_germ ⊤ _ fun x hx => ?_
    exact (Scheme.mem_basicOpen D.toScheme _ x hx).1 (by rw [he]; trivial)
  let invB : Γ(D.toScheme, ⊤) := ↑(hB.unit⁻¹)
  have hBi : B * invB = 1 := hB.unit.mul_inv
  have liftFactor {Y : Scheme} (g : Y ⟶ S) (c e : Γ(Y, ⊤)) (he : IsUnit e) :
      Set.range (pairMap g c e) ⊆ Set.range D.ι := by
    rw [Scheme.Opens.range_ι]
    have hpre : pairMap g c e ⁻¹ᵁ D = ⊤ := by
      change pairMap g c e ⁻¹ᵁ P.basicOpen (secondCoord S) = ⊤
      rw [Scheme.preimage_basicOpen_top, lineMap_appTop, Scheme.basicOpen_of_isUnit _ he]
    rintro z ⟨y, rfl⟩
    change y ∈ pairMap g c e ⁻¹ᵁ D
    rw [hpre]
    trivial
  let up := IsOpenImmersion.lift D.ι (pairMap d (A * B) B) (liftFactor _ _ _ hB)
  let down := IsOpenImmersion.lift D.ι (pairMap d (A * invB) B) (liftFactor _ _ _ hB)
  have hup : up ≫ D.ι = pairMap d (A * B) B := IsOpenImmersion.lift_fac _ _ _
  have hdown : down ≫ D.ι = pairMap d (A * invB) B := IsOpenImmersion.lift_fac _ _ _
  have hAB {g : D.toScheme ⟶ D.toScheme} {a' : Γ(D.toScheme, ⊤)}
      (h : g ≫ D.ι = pairMap d a' B) : g ≫ d = d ∧ g.appTop A = a' ∧ g.appTop B = B := by
    refine ⟨?_, ?_, ?_⟩
    · change g ≫ D.ι ≫ ratioPlaneBase S = d
      rw [← Category.assoc, h, pairMap_proj]
    · change g.appTop (D.ι.appTop (firstCoord S)) = a'
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, h, pairMap_first]
    · change g.appTop (D.ι.appTop (secondCoord S)) = B
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, h, lineMap_appTop]
  obtain ⟨hu₁, hu₂, hu₃⟩ := hAB hup
  obtain ⟨hd₁, hd₂, hd₃⟩ := hAB hdown
  have hu₄ : up.appTop invB = invB := by
    have hh := congrArg up.appTop.hom hBi
    rw [map_mul, map_one] at hh
    change up.appTop B * up.appTop invB = 1 at hh
    rw [hu₃] at hh
    exact hB.mul_left_cancel (hh.trans hBi.symm)
  have hid : pairMap d A B = D.ι := by
    rw [show pairMap d A B = D.ι ≫ pairMap (ratioPlaneBase S) (firstCoord S) (secondCoord S)
      from (comp_pairMap _ _ _ _).symm, pairMap_self, Category.comp_id]
  have hinv : up ≫ down = 𝟙 _ := by
    apply (cancel_mono D.ι).mp
    rw [Category.assoc, hdown, comp_pairMap, hu₁, map_mul, hu₂, hu₃, hu₄,
      mul_assoc, hBi, mul_one, hid, Category.id_comp]
  have hinv' : down ≫ up = 𝟙 _ := by
    apply (cancel_mono D.ι).mp
    rw [Category.assoc, hup, comp_pairMap, hd₁, map_mul, hd₂, hd₃,
      mul_assoc, mul_comm invB B, hBi, mul_one, hid, Category.id_comp]
  have hIso : IsIso up := ⟨⟨down, hinv, hinv'⟩⟩
  let q := IsOpenImmersion.lift D.ι (pairMap f r b) (liftFactor _ _ _ hb)
  have hq : q ≫ D.ι = pairMap f r b := IsOpenImmersion.lift_fac _ _ _
  have hqdata : q ≫ d = f ∧ q.appTop A = r ∧ q.appTop B = b := by
    refine ⟨?_, ?_, ?_⟩
    · change q ≫ D.ι ≫ ratioPlaneBase S = _
      rw [← Category.assoc, hq, pairMap_proj]
    · change q.appTop (D.ι.appTop (firstCoord S)) = r
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hq, pairMap_first]
    · change q.appTop (D.ι.appTop (secondCoord S)) = b
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hq, lineMap_appTop]
  have hEq : q ≫ (up ≫ D.ι) = pairMap f a b := by
    rw [hup, comp_pairMap, hqdata.1, map_mul, hqdata.2.1, hqdata.2.2, hr]
  have he : Etale (q ≫ (up ≫ D.ι)) := hEq.symm ▸ inferInstanceAs (Etale (pairMap f a b))
  have : Etale q := Etale.of_comp q (up ≫ D.ι)
  have : Etale (q ≫ D.ι) := inferInstance
  have : Etale (pairMap f r b) := hq ▸ ‹Etale (q ≫ D.ι)›
  rw [← lineMap_over (lineMap f r) b]
  have := line_smooth (line S)
  exact SmoothOfRelativeDimension.etale_comp 1 _ _

#print axioms smooth_lineMap_of_ratio_etale_pair

end HartshorneC.OddSplit

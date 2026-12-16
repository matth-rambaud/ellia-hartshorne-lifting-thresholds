module

public import HartshorneC.OddShearMatrix
public import HartshorneC.OddShearIncidence

/-! Frobenius on the ambient space and disjoint projective translates. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HartshorneC.OddGrid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem ambient_id (R : CommRingCat) : ambientMap (𝟙 R) = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [ambientMap_fst, Category.id_comp]
  · change ambientMap (𝟙 R) ≫ structureMap R = 𝟙 _ ≫ structureMap R
    rw [ambientMap_structure, Spec.map_id, Category.comp_id, Category.id_comp]

def ambientIso {R : CommRingCat} (f : R ≅ R) : P3 R ≅ P3 R where
  hom := ambientMap f.inv
  inv := ambientMap f.hom
  hom_inv_id := by rw [← ambientMap_comp, f.hom_inv_id, ambient_id]
  inv_hom_id := by rw [← ambientMap_comp, f.inv_hom_id, ambient_id]

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]

def phi := ambientIso (frobeniusEquiv k p).toCommRingCatIso

theorem phi_shear (x : Fin 4 → k) (z : P3 (.of k)) :
    pointAction (phi p k) (shearAction x z) =
      shearAction (fun i => x i ^ p) (pointAction (phi p k) z) := by
  have he := move_map (CommRingCat.ofHom (frobenius k p)) (shearGL x)
  rw [shearGL_map] at he
  have eq : (move (.of k) (shearGL x)).hom ≫ (phi p k).hom =
      (phi p k).hom ≫ (move (.of k) (shearGL (fun i => x i ^ p))).hom := by
    apply (cancel_mono (phi p k).inv).mp
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc]
    change _ = (phi p k).hom ≫ (move _ (shearGL (fun i => (CommRingCat.ofHom (frobenius k p)).hom (x i)))).hom ≫
      ambientMap (CommRingCat.ofHom (frobenius k p))
    rw [← he]
    exact (Iso.hom_inv_id_assoc (phi p k) _).symm
  exact congrArg (fun u : P3 (.of k) ⟶ P3 (.of k) => u z) eq

open MvPolynomial
theorem exists_disjoint_obstructed_translate [IsAlgClosed k] {C : Scheme}
    (i : C ⟶ P3 (.of k)) (hn : ¬ HasFlatEmbeddedLift i
      (CommRingCat.ofHom (OddLegendre.wittReduction p k)))
    (r : ℕ) (hr : 0 < r)
    (hper : (pointAction (phi p k))^[r] '' Set.range i = Set.range i)
    (hbad : ∀ j : Fin r, ∃ Q : MvPolynomial (Fin 4) k, Q ≠ 0 ∧
      ∀ x, ¬ Disjoint (Set.range i)
        (shearAction x '' ((pointAction (phi p k))^[j.val] '' Set.range i)) → eval x Q = 0) :
    ∃ (m : ℕ) (x : Fin 4 → k), 0 < m ∧ r ∣ m ∧ (∀ j, x j ^ (p ^ (2*m)) = x j) ∧
      let t := i ≫ (move (.of k) (shearGL x)).hom
      (¬ HasFlatEmbeddedLift t (CommRingCat.ofHom (OddLegendre.wittReduction p k))) ∧
      Pairwise (fun a b : Fin (2*m) =>
        Disjoint ((pointAction (phi p k))^[a.val] '' Set.range t)
          ((pointAction (phi p k))^[b.val] '' Set.range t)) := by
  obtain ⟨m,x,hm,hd,hx,hs⟩ := disjoint_translate p r hr (pointAction (phi p k))
    (Set.range i) hper shearAction shearAction_sub (phi_shear p k) hbad
  refine ⟨m,x,hm,hd,hx,no_witt_lift_any_translate p k i hn _,?_⟩
  rw [show Set.range (i ≫ (move (.of k) (shearGL x)).hom) =
    shearAction x '' Set.range i from Set.range_comp (⇑(shearAction x)) (⇑i)]
  exact hs

#print axioms exists_disjoint_obstructed_translate
end HartshorneC.OddGrid

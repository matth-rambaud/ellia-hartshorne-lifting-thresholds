module
public import HartshorneC.OddPencilEtale
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth

/-! A coordinate with a complementary parameter is a smooth pencil locally. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace IsLocalRing
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}}

abbrev line (Y : Scheme.{0}) := 𝔸(Fin 1; Y)

theorem line_smooth (Y : Scheme.{0}) [IsAffine Y] :
    SmoothOfRelativeDimension 1 (line Y ↘ Y) := by
  let c := Spec.map (CommRingCat.ofHom (MvPolynomial.C :
    ↥Γ(Y, ⊤) →+* MvPolynomial (Fin 1) ↥Γ(Y, ⊤)))
  have : SmoothOfRelativeDimension 1 c := smoothOfRelativeDimension_specMap_C _ _
  have : SmoothOfRelativeDimension 1 (c ≫ Y.isoSpec.inv) :=
    smoothOfRelativeDimension_comp (n := 1) (m := 0) _ _
  let e := AffineSpace.isoOfIsAffine (Fin 1) Y
  have he : line Y ↘ Y = e.hom ≫ c ≫ Y.isoSpec.inv := by
    unfold c e
    rw [← AffineSpace.isoOfIsAffine_inv_over (n := Fin 1) (S := Y), Iso.hom_inv_id_assoc]
  rw [he]
  exact smoothOfRelativeDimension_comp (n := 0) (m := 1) _ _

def lineMap (f : X ⟶ Y) (a : Γ(X,⊤)) : X ⟶ line Y :=
  AffineSpace.homOfVector f (fun _ => a)

@[reassoc (attr := simp)] theorem lineMap_over (f : X ⟶ Y) (a : Γ(X,⊤)) :
    lineMap f a ≫ (line Y ↘ Y) = f := AffineSpace.homOfVector_over _ _

theorem lineMap_germ (f : X ⟶ Y) (a : Γ(X,⊤)) (x : X) :
    (X.presheaf.Γgerm x).hom a ∈ Set.range ((lineMap f a).stalkMap x).hom := by
  let g := lineMap f a
  let c := AffineSpace.coord Y (0 : Fin 1)
  refine ⟨((line Y).presheaf.Γgerm (g x)).hom c, ?_⟩
  have he : g.appTop c = a := AffineSpace.homOfVector_appTop_coord _ _ _
  exact (g.germ_stalkMap_apply ⊤ x trivial c).trans (congrArg (X.presheaf.Γgerm x).hom he)

theorem etale_lineMap_of_parameters (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 f]
    (a b : Γ(X,⊤)) (x : X) (hx : IsClosed ({x} : Set X))
    (hspan : Ideal.span {(X.presheaf.Γgerm x).hom a,(X.presheaf.Γgerm x).hom b} =
      maximalIdeal (X.presheaf.stalk x)) :
    EtaleAt (lineMap (lineMap f a) b) x := by
  let S := Spec (.of k)
  let q := line S ↘ S
  let r := line (line S) ↘ line S
  let h := lineMap (lineMap f a) b
  have : SmoothOfRelativeDimension 1 q := line_smooth S
  have : SmoothOfRelativeDimension 1 r := line_smooth (line S)
  have : SmoothOfRelativeDimension 2 (r ≫ q) := smoothOfRelativeDimension_comp (n := 1) (m := 1) _ _
  have he : h ≫ r = lineMap f a := lineMap_over _ _
  have : SmoothOfRelativeDimension 2 (h ≫ r ≫ q) := by
    rw [← Category.assoc, he, lineMap_over]; infer_instance
  have hu : EtaleAt h x := by
    apply etale_pair (r ≫ q) h x hx
    let m := maximalIdeal (X.presheaf.stalk x)
    have aux (z : X.presheaf.stalk x) (hz : z ∈ m) (hr : z ∈ Set.range (h.stalkMap x).hom) :
        z ∈ Ideal.map (h.stalkMap x).hom (maximalIdeal _) := by
      obtain ⟨v,rfl⟩ := hr
      apply Ideal.mem_map_of_mem
      rw [← maximalIdeal_comap (h.stalkMap x).hom]
      exact hz
    rw [← hspan, Ideal.span_le]
    have hmem {z} (hz : z ∈ ({(X.presheaf.Γgerm x).hom a,(X.presheaf.Γgerm x).hom b} : Set _)) :
        z ∈ m := by rw [show m = _ from hspan.symm]; exact Ideal.subset_span hz
    intro z hz
    apply aux z (hmem hz)
    rcases hz with rfl|rfl
    · have ha := lineMap_germ f a x
      rw [← he, Scheme.Hom.stalkMap_comp] at ha
      obtain ⟨v,hv⟩ := ha
      exact ⟨_,hv⟩
    · exact lineMap_germ _ _ _
  exact hu

theorem smooth_lineMap_of_parameters (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 f]
    (a b : Γ(X,⊤)) (x : X) (hx : IsClosed ({x} : Set X))
    (hspan : Ideal.span {(X.presheaf.Γgerm x).hom a,(X.presheaf.Γgerm x).hom b} =
      maximalIdeal (X.presheaf.stalk x)) :
    ∃ V : X.Opens, x ∈ V ∧ SmoothOfRelativeDimension 1 (V.ι ≫ lineMap f a) := by
  let S := Spec (.of k)
  let q := line S ↘ S
  let r := line (line S) ↘ line S
  let h := lineMap (lineMap f a) b
  have : SmoothOfRelativeDimension 1 r := line_smooth (line S)
  have he : h ≫ r = lineMap f a := lineMap_over _ _
  have hu := etale_lineMap_of_parameters f a b x hx hspan
  obtain ⟨V,-,hxV,het⟩ := exists_isAffineOpen_etale_comp_ι_of_etaleAt h x hu
  refine ⟨V,hxV,?_⟩
  rw [← he, ← Category.assoc]
  exact SmoothOfRelativeDimension.etale_comp 1 _ _

#print axioms smooth_lineMap_of_parameters
end HartshorneC.OddSplit

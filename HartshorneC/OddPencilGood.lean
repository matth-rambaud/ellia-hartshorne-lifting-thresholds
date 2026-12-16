module
public import HartshorneC.OddPencilParameters

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing
open Stacks.ProjectiveFromSections Stacks.Ample Stacks.Divisors
namespace HartshorneC.OddSplit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L] (t s : Γ(L,⊤))

def pencilGood : X.Opens :=
  ⨆ U : {U : X.Opens // ∃ h : U ≤ nvOpen L t, SmoothOfRelativeDimension 1 (pencil f t s U h)}, U.val

theorem pencilGood_le : pencilGood f t s ≤ nvOpen L t :=
  iSup_le fun U => U.property.choose

theorem le_pencilGood {U : X.Opens} (h : U ≤ nvOpen L t)
    (hs : SmoothOfRelativeDimension 1 (pencil f t s U h)) : U ≤ pencilGood f t s :=
  le_iSup (fun V : {V : X.Opens // ∃ h : V ≤ nvOpen L t,
    SmoothOfRelativeDimension 1 (pencil f t s V h)} => V.val) ⟨U,h,hs⟩

theorem pencilGood_smooth : SmoothOfRelativeDimension 1
    (pencil f t s (pencilGood f t s) (pencilGood_le f t s)) := by
  let : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension.{0} 1)
  let G := pencilGood f t s
  let ι := {U : X.Opens // ∃ h : U ≤ nvOpen L t, SmoothOfRelativeDimension 1 (pencil f t s U h)}
  have hle : ∀ U : ι, U.val ≤ G := fun U => le_iSup (fun V : ι => V.val) U
  let 𝒰 : G.toScheme.OpenCover :=
    Scheme.Cover.mkOfCovers ι (fun U => U.val.toScheme) (fun U => X.homOfLE (hle U))
      (fun y => by
        have hy : G.ι y ∈ G := y.property
        obtain ⟨U, hyU⟩ := Opens.mem_iSup.mp hy
        refine ⟨U, ⟨G.ι y, hyU⟩, ?_⟩
        apply G.ι.isOpenEmbedding.injective
        change (X.homOfLE (hle U) ≫ G.ι) _ = _
        rw [Scheme.homOfLE_ι]
        rfl)
  refine IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension.{0} 1) 𝒰
    fun U => ?_
  change SmoothOfRelativeDimension 1 (X.homOfLE (hle U) ≫ pencil f t s G _)
  rw [pencil_res]
  exact U.property.choose_spec

#print axioms pencilGood_smooth
end HartshorneC.OddSplit

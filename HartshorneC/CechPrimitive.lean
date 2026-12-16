module

public import StacksFrontier.Topology.Sheaves.Cohomology.Locality.CohomologyVanishesLocally
public import StacksFrontier.Topology.Sheaves.Cohomology.CechToCohomology.DegreeOneFlasqueVanishing
public import StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.ModuleRestrictionVanishing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
A cocycle of any sheaf of modules becomes a coboundary after embedding
the sheaf into an injective object. The index set need not be finite.

Adapted from AxiomMath/Stacks at 0fda22615cc667db43a1f335ab21abba659c976e,
AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/LipDCechOneVanishing
and LipDPuncturedRestriction, under the Apache License, version 2.0.
The specialization to the structure sheaf and its chosen resolution is
replaced here by an arbitrary module, an injective object, and a map.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace HartshorneC.Cech

variable {T : Type u} [TopologicalSpace T] (R : Sheaf (Opens.grothendieckTopology T) RingCat.{u})

/-- Restrictions of sections compose. -/
theorem secRestrict_app_comp {U V W : Opens T} (h₁ : U ≤ V) (h₂ : V ≤ W) (M : SheafOfModules R)
    (s : (secF R W).obj M) :
    (secRestrict R h₁).app M ((secRestrict R h₂).app M s) =
      (secRestrict R (h₁.trans h₂)).app M s := by
  change ((SheafOfModules.toSheaf R).obj M).obj.map (homOfLE h₁).op
      (((SheafOfModules.toSheaf R).obj M).obj.map (homOfLE h₂).op s) =
    ((SheafOfModules.toSheaf R).obj M).obj.map (homOfLE (h₁.trans h₂)).op s
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- Restriction of sections commutes with morphisms of sheaves of modules. -/
theorem secRestrict_app_map {U V : Opens T} (h : U ≤ V) {M N : SheafOfModules R} (φ : M ⟶ N)
    (s : (secF R V).obj M) :
    (secRestrict R h).app N ((secF R V).map φ s) =
      (secF R U).map φ ((secRestrict R h).app M s) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, (secRestrict R h).naturality φ]

/-- The underlying abelian sheaf of a sheaf of modules, as a sheaf on `TopCat.of T`. -/
def topSheaf (M : SheafOfModules.{u} R) : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of T) :=
  ⟨((SheafOfModules.toSheaf R).obj M).obj, ((SheafOfModules.toSheaf R).obj M).property⟩

/-- The restriction of the Čech machinery is restriction of sections. -/
theorem restr_topSheaf (M : SheafOfModules.{u} R) {U V : Opens T} (h : U ≤ V)
    (s : (secF R V).obj M) :
    CechCochains.restr (X := TopCat.of T) (topSheaf R M).presheaf h s =
      (secRestrict R h).app M s :=
  rfl

/-- The Čech differential of a `0`-cochain, as a difference of restrictions of sections. -/
theorem cechD_zero_topSheaf {J : Type u} (V : J → Opens T) (M : SheafOfModules.{u} R)
    (b : CechCochains.Cochain (X := TopCat.of T) V (topSheaf R M).presheaf 0) (i : Fin 2 → J) :
    (CechCochains.cechD (X := TopCat.of T) V (topSheaf R M).presheaf 0 b i :
        (secF R (CechCochains.inter (X := TopCat.of T) V i)).obj M) =
      (secRestrict R (CechCochains.inter_le_omit (X := TopCat.of T) V i 0)).app M
          (b (i ∘ Fin.succAbove 0)) -
        (secRestrict R (CechCochains.inter_le_omit (X := TopCat.of T) V i 1)).app M
          (b (i ∘ Fin.succAbove 1)) := by
  have hs2 : ∀ {N : Type u} [AddCommGroup N] (x y : N),
      (-1 : ℤ) ^ ((0 : Fin 2) : ℕ) • x + (-1 : ℤ) ^ ((1 : Fin 2) : ℕ) • y = x - y := by
    intro N _ x y
    simp [sub_eq_add_neg]
  exact (CechCochains.cechD_apply (X := TopCat.of T) V b i).trans
    ((Fin.sum_univ_two _).trans (hs2 _ _))

/-- Restriction along `U ≤ U` is the identity. -/
theorem secRestrict_app_self (M : SheafOfModules.{u} R) {U : Opens T} (h : U ≤ U)
    (s : (secF R U).obj M) : (secRestrict R h).app M s = s := by
  change ((SheafOfModules.toSheaf R).obj M).obj.map (homOfLE h).op s = s
  rw [show (homOfLE h).op = 𝟙 (op U) from rfl, CategoryTheory.Functor.map_id]
  rfl

/-- Two restrictions with the same source and target agree. -/
theorem secRestrict_app_congr (M : SheafOfModules.{u} R) {U V : Opens T} (h h' : U ≤ V)
    (s : (secF R V).obj M) : (secRestrict R h).app M s = (secRestrict R h').app M s := rfl

/-- Two restrictions of a Čech cochain of `topSheaf R M` along equal indices agree. -/
theorem secRestrict_app_cochain_congr (M : SheafOfModules.{u} R) {J : Type u} {V : J → Opens T}
    {p : ℕ} (s : CechCochains.Cochain (X := TopCat.of T) V (topSheaf R M).presheaf p)
    {i i' : Fin (p + 1) → J} (h : i = i') {W : Opens T}
    (h₁ : W ≤ CechCochains.inter (X := TopCat.of T) V i)
    (h₂ : W ≤ CechCochains.inter (X := TopCat.of T) V i') :
    (secRestrict R h₁).app M (s i) = (secRestrict R h₂).app M (s i') := by
  subst h
  rfl

variable {M I : SheafOfModules.{u} R}

/-- The image in `I` of a family of sections of the source module on the pairwise overlaps, as a
Čech `1`-cochain. -/
def imageCochain (j : M ⟶ I) {J : Type u} (V : J → Opens T)
    (q : ∀ a b, (secF R (V a ⊓ V b)).obj M) :
    CechCochains.Cochain (X := TopCat.of T) V (topSheaf R I).presheaf 1 :=
  fun i => (secRestrict R (le_inf (iInf_le _ 0) (iInf_le _ 1) :
    CechCochains.inter (X := TopCat.of T) V i ≤ V (i 0) ⊓ V (i 1))).app _
      ((secF R _).map j (q (i 0) (i 1)))

/-- Restricting `imageCochain` is restricting the original family, then mapping it to `I`. -/
theorem secRestrict_app_imageCochain (j : M ⟶ I)
    {J : Type u} (V : J → Opens T) (q : ∀ a b, (secF R (V a ⊓ V b)).obj M)
    (i : Fin 2 → J) {W : Opens T} (h : W ≤ CechCochains.inter (X := TopCat.of T) V i)
    {a b : J} (ha : i 0 = a) (hb : i 1 = b) (hab : W ≤ V a ⊓ V b) :
    (secRestrict R h).app _ (imageCochain R j V q i) =
      (secF R W).map j ((secRestrict R hab).app _ (q a b)) := by
  subst ha hb
  simp only [imageCochain]
  rw [secRestrict_app_comp, secRestrict_app_map]

/-- The image in `I` of a cocycle of the source module is a Čech cocycle. -/
theorem cechD_imageCochain (j : M ⟶ I)
    {J : Type u} (V : J → Opens T)
    (q : ∀ a b, (secF R (V a ⊓ V b)).obj M)
    (hq : ∀ a b c,
      (secRestrict R (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) :
          V a ⊓ V b ⊓ V c ≤ V a ⊓ V b)).app _ (q a b) +
        (secRestrict R (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
          V a ⊓ V b ⊓ V c ≤ V b ⊓ V c)).app _ (q b c) =
      (secRestrict R (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
          V a ⊓ V b ⊓ V c ≤ V a ⊓ V c)).app _ (q a c)) :
    CechCochains.cechD (X := TopCat.of T) V (topSheaf R I).presheaf 1
      (imageCochain R j V q) = 0 := by
  have hterm : ∀ (i : Fin 2 → J) {W : Opens T}
      (h : W ≤ CechCochains.inter (X := TopCat.of T) V i)
      {a b : J} (ha : i 0 = a) (hb : i 1 = b) (hab : W ≤ V a ⊓ V b),
      CechCochains.restr (X := TopCat.of T) (topSheaf R I).presheaf h
          (imageCochain R j V q i) =
        (secF R W).map j ((secRestrict R hab).app _ (q a b)) :=
    fun i W h a b ha hb hab =>
      (restr_topSheaf R _ h _).trans (secRestrict_app_imageCochain R j V q i h ha hb hab)
  funext x
  rw [CechCochains.cechD_apply, Fin.sum_univ_three, CechCochains.Cochain.zero_apply]
  have hx : CechCochains.inter (X := TopCat.of T) V x ≤ V (x 0) ⊓ V (x 1) ⊓ V (x 2) :=
    le_inf (le_inf (iInf_le _ 0) (iInf_le _ 1)) (iInf_le _ 2)
  rw [hterm _ _ (a := x 1) (b := x 2) rfl rfl (le_inf (hx.trans (inf_le_left.trans inf_le_right))
      (hx.trans inf_le_right)),
    hterm _ _ (a := x 0) (b := x 2) rfl rfl (le_inf (hx.trans (inf_le_left.trans inf_le_left))
      (hx.trans inf_le_right)),
    hterm _ _ (a := x 0) (b := x 1) rfl rfl (le_inf (hx.trans (inf_le_left.trans inf_le_left))
      (hx.trans (inf_le_left.trans inf_le_right)))]
  have h3 := congrArg ((secF R _).map j)
    (congrArg ((secRestrict R hx).app _) (hq (x 0) (x 1) (x 2)))
  rw [map_add, map_add, secRestrict_app_comp, secRestrict_app_comp, secRestrict_app_comp,
    ← sub_eq_zero] at h3
  refine Eq.trans ?_ h3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, neg_one_sq]
  abel

/-- **Step 1: the image of the cocycle in `I` is a Čech coboundary**, because the underlying
abelian sheaf of the injective module `I` is flasque. -/
theorem exists_primitive [Injective I] (j : M ⟶ I)
    {J : Type u} (V : J → Opens T)
    (q : ∀ a b, (secF R (V a ⊓ V b)).obj M)
    (hq : ∀ a b c,
      (secRestrict R (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) :
          V a ⊓ V b ⊓ V c ≤ V a ⊓ V b)).app _ (q a b) +
        (secRestrict R (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
          V a ⊓ V b ⊓ V c ≤ V b ⊓ V c)).app _ (q b c) =
      (secRestrict R (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
          V a ⊓ V b ⊓ V c ≤ V a ⊓ V c)).app _ (q a c)) :
    ∃ w : ∀ a, (secF R (V a)).obj I, ∀ a c, (secF R _).map j (q a c) =
      (secRestrict R inf_le_left).app _ (w a) - (secRestrict R inf_le_right).app _ (w c) := by
  have : (topSheaf R I).IsFlasque :=
    Stacks.Topology.isFlasque_toSheaf_of_injective (X := TopCat.of T) R I
  obtain ⟨b, hb⟩ := Stacks.Cohomology.CechOne.exists_cechD_eq_of_isFlasque (X := TopCat.of T) V
    (topSheaf R I) (imageCochain R j V q) (cechD_imageCochain R j V q hq)
  have hle1 : ∀ a : J, V a ≤ CechCochains.inter (X := TopCat.of T) V (fun _ : Fin 1 => a) :=
    fun a => le_iInf fun _ => le_rfl
  let w : ∀ a, (secF R (V a)).obj I := fun a =>
    -(secRestrict R (hle1 a)).app _ (b (fun _ => a))
  refine ⟨w, fun a c => ?_⟩
  let i : Fin 2 → J := ![a, c]
  have hi : V a ⊓ V c ≤ CechCochains.inter (X := TopCat.of T) V i :=
    le_iInf fun k => by fin_cases k <;> [exact inf_le_left; exact inf_le_right]
  have h1 := congrArg ((secRestrict R hi).app _) (congrFun hb i)
  rw [secRestrict_app_imageCochain R j V q i hi (a := a) (b := c) rfl rfl le_rfl,
    secRestrict_app_self] at h1
  have e01 : ∀ (k : Fin 2) (x : J) (hk : i ∘ Fin.succAbove k = fun _ => x)
      (hx : V a ⊓ V c ≤ V x),
      (secRestrict R hi).app _ ((secRestrict R
        (CechCochains.inter_le_omit (X := TopCat.of T) V i k)).app _ (b (i ∘ Fin.succAbove k))) =
      (secRestrict R (hx.trans (hle1 x))).app _ (b (fun _ => x)) := fun k x hk hx =>
    (secRestrict_app_comp R hi _ _ _).trans (secRestrict_app_cochain_congr R _ b hk _ _)
  have e23 : ∀ (x : J) (hx : V a ⊓ V c ≤ V x),
      (secRestrict R hx).app _ (w x) =
        -(secRestrict R (hx.trans (hle1 x))).app _ (b (fun _ => x)) := fun x hx => by
    simp only [w, map_neg]
    exact congrArg Neg.neg (secRestrict_app_comp R _ _ _ _)
  rw [← h1, cechD_zero_topSheaf, map_sub,
    e01 0 c (by funext k; fin_cases k; rfl) inf_le_right,
    e01 1 a (by funext k; fin_cases k; rfl) inf_le_left, e23 a inf_le_left, e23 c inf_le_right]
  abel


end HartshorneC.Cech

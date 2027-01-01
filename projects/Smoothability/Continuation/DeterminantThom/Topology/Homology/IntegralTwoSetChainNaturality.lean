/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Topology.Homology.IntegralTwoSetChainSequence
import Continuation.DeterminantThom.Topology.Homology.IntegralSmallChainNaturality

/-! # IntegralTwoSetChainNaturality
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.IntegralTwoSetChainNaturality
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set
open IntegralTwoSetChainSequence
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Actual pair maps induce maps on the original intersections. -/
def intersection (f : C(X, Y)) {A B : Set X} {C D : Set Y}
    (hA : MapsTo f A C) (hB : MapsTo f B D) :
    integralSingularChains ↥(A ∩ B) ⟶ integralSingularChains ↥(C ∩ D) :=
  integralSingularChainMap (singularPairRestriction f (fun _ h => ⟨hA h.1, hB h.2⟩))

theorem left_natural (f : C(X, Y)) {A B : Set X} {C D : Set Y}
    (hA : MapsTo f A C) (hB : MapsTo f B D) :
    intersection f hA hB ≫ left C D =
      left A B ≫ integralSingularChainMap (singularPairRestriction f hA) := by
  rw [intersection, left, left, ← integralSingularChainMap_comp, ← integralSingularChainMap_comp]
  rfl

theorem right_natural (f : C(X, Y)) {A B : Set X} {C D : Set Y}
    (hA : MapsTo f A C) (hB : MapsTo f B D) :
    intersection f hA hB ≫ right C D =
      right A B ≫ integralSingularChainMap (singularPairRestriction f hB) := by
  rw [intersection, right, right, ← integralSingularChainMap_comp, ← integralSingularChainMap_comp]
  rfl

theorem cover_maps (f : C(X, Y)) {A B : Set X} {C D : Set Y}
    (hA : MapsTo f A C) (hB : MapsTo f B D) :
    ∀ i, ∃ j, MapsTo f (twoSetCover A B i) (twoSetCover C D j) := by
  intro i
  cases i with
  | false => exact ⟨false, hA⟩
  | true => exact ⟨true, hB⟩

/-- The genuine small-chain map for the two actual carriers. -/
def smallMap (f : C(X, Y)) {A B : Set X} {C D : Set Y}
    (hA : MapsTo f A C) (hB : MapsTo f B D) :
    integralSingularSmallComplex (twoSetCover A B) ⟶ integralSingularSmallComplex (twoSetCover
      C D) :=
  IntegralSmallChainNaturality.map f _ _ (cover_maps f hA hB)

theorem left_small_natural (f : C(X, Y)) {A B : Set X} {C D : Set Y}
    (hA : MapsTo f A C) (hB : MapsTo f B D) :
    integralSingularChainMap (singularPairRestriction f hA) ≫
        integralSingularChainToSmall (twoSetCover C D) false =
      integralSingularChainToSmall (twoSetCover A B) false ≫ smallMap f hA hB := by
  apply (cancel_mono (integralSingularSmallInclusion (twoSetCover C D))).mp
  rw [Category.assoc, integralSingularChainToSmall_inclusion, Category.assoc,
    show smallMap f hA hB ≫ integralSingularSmallInclusion (twoSetCover C D) =
      integralSingularSmallInclusion (twoSetCover A B) ≫ integralSingularChainMap f from
        IntegralSmallChainNaturality.inclusion_naturality f _ _ _,
    ← Category.assoc, integralSingularChainToSmall_inclusion]
  exact (integralSingularChainMap_pair_square f hA).symm

theorem right_small_natural (f : C(X, Y)) {A B : Set X} {C D : Set Y}
    (hA : MapsTo f A C) (hB : MapsTo f B D) :
    integralSingularChainMap (singularPairRestriction f hB) ≫
        integralSingularChainToSmall (twoSetCover C D) true =
      integralSingularChainToSmall (twoSetCover A B) true ≫ smallMap f hA hB := by
  apply (cancel_mono (integralSingularSmallInclusion (twoSetCover C D))).mp
  rw [Category.assoc, integralSingularChainToSmall_inclusion, Category.assoc,
    show smallMap f hA hB ≫ integralSingularSmallInclusion (twoSetCover C D) =
      integralSingularSmallInclusion (twoSetCover A B) ≫ integralSingularChainMap f from
        IntegralSmallChainNaturality.inclusion_naturality f _ _ _,
    ← Category.assoc, integralSingularChainToSmall_inclusion]
  exact (integralSingularChainMap_pair_square f hB).symm

/-- Naturality of the entire original two-set chain sequence. -/
def map (f : C(X, Y)) {A B : Set X} {C D : Set Y}
    (hA : MapsTo f A C) (hB : MapsTo f B D) : sequence A B ⟶ sequence C D where
  τ₁ := intersection f hA hB
  τ₂ := biprod.map (integralSingularChainMap (singularPairRestriction f hA))
    (integralSingularChainMap (singularPairRestriction f hB))
  τ₃ := smallMap f hA hB
  comm₁₂ := by
    apply biprod.hom_ext
    · change (intersection f hA hB ≫ difference C D) ≫ biprod.fst =
        (difference A B ≫ biprod.map _ _) ≫ biprod.fst
      simp only [difference, Category.assoc, biprod.lift_fst, biprod.map_fst, biprod.lift_fst_assoc]
      exact left_natural f hA hB
    · change (intersection f hA hB ≫ difference C D) ≫ biprod.snd =
        (difference A B ≫ biprod.map _ _) ≫ biprod.snd
      simp only [difference, Category.assoc, biprod.lift_snd, biprod.map_snd, biprod.lift_snd_assoc,
        Preadditive.comp_neg, Preadditive.neg_comp]
      exact congrArg Neg.neg (right_natural f hA hB)
  comm₂₃ := by
    apply biprod.hom_ext'
    · change biprod.inl ≫ (biprod.map _ _ ≫ sum C D) =
        biprod.inl ≫ (sum A B ≫ smallMap f hA hB)
      simp only [sum, biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc]
      exact left_small_natural f hA hB
    · change biprod.inr ≫ (biprod.map _ _ ≫ sum C D) =
        biprod.inr ≫ (sum A B ≫ smallMap f hA hB)
      simp only [sum, biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc]
      exact right_small_natural f hA hB

end IndexTheory.Index.IntegralTwoSetChainNaturality

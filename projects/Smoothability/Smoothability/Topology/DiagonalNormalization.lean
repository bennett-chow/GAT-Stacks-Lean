/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.PuncturedTopCohomology
public import Smoothability.Topology.ModTwoDiagonalClass

/-! # Fundamental-class normalization of the original diagonal class -/

public section

open CategoryTheory Limits DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff
noncomputable section
namespace Smoothability
variable (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace Model4 X] [SimplyConnectedSpace X]

/-- A local generator along an original point fibre normalizes the absolute diagonal class. -/
theorem diagonalLocalGenerator_absolute_point_eq_topClass
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u) (x : X)
    (d : (TopPair.ofSubset (X := TopCat.of (X × X)) (Set.diagonal X)ᶜ).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 4)
    (hd : Submodule.span (ZMod 2) (Set.singleton
      (TopPair.singularCohomologyMap (diagonalPointPairMap X x) 4 d)) = ⊤) :
    singularModuleCohomologyMap (ZMod 2) 4
      ((ContinuousMap.const X x).prodMk (.id X))
      ((TopPair.ofSubset (X := TopCat.of (X × X)) (Set.diagonal X)ᶜ).singularCohomologyπ
        (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 4 d) =
      modTwoTopClass X u hu := by
  have hf : TopPair.Hom.fst (diagonalPointPairMap X x) =
      TopCat.ofHom ((ContinuousMap.const X x).prodMk (.id X)) := by
    ext y
    exact diagonalPointPairMap_fst_apply X x y
  have hnat := ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality
    (R := ModuleCat.of (ZMod 2) (ZMod 2)) (k := ZMod 2)
    (M := ModuleCat.of (ZMod 2) (ZMod 2)) (diagonalPointPairMap X x) 4) d
  rw [hf] at hnat
  exact hnat.trans (modTwoLocalGenerator_absolute_eq_topClass X u hu x _ hd)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [ChartedSpace H X] [IsManifold I ∞ X]

/-- The actual canonical diagonal class restricts to the normalized original top class. -/
theorem modTwoDiagonalClass_point_eq_topClass (hE : Module.finrank ℝ E = 4)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u) (x : X) :
    singularModuleCohomologyMap (ZMod 2) 4 ((ContinuousMap.const X x).prodMk (.id X))
      (hE ▸ modTwoDiagonalClass I X) = modTwoTopClass X u hu := by
  have step (n : ℕ) (hn : n = 4)
      (d : (TopPair.ofSubset (X := TopCat.of (X × X)) (Set.diagonal X)ᶜ).singularCohomology
        (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) n)
      (hd : Submodule.span (ZMod 2) (Set.singleton
        (TopPair.singularCohomologyMap (diagonalPointPairMap X x) n d)) = ⊤) :
      singularModuleCohomologyMap (ZMod 2) 4 ((ContinuousMap.const X x).prodMk (.id X))
        (hn ▸ (TopPair.ofSubset (X := TopCat.of (X × X)) (Set.diagonal X)ᶜ).singularCohomologyπ
          (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) n d) =
        modTwoTopClass X u hu := by
    subst n
    exact diagonalLocalGenerator_absolute_point_eq_topClass X u hu x d hd
  exact step _ hE (modTwoDiagonalThomClass I X) (span_modTwoDiagonalThomClass_local I X x)

/-- Every point-fibre restriction of the actual diagonal class evaluates to one on the
coefficient image of the original integral fundamental class. -/
theorem modTwoDiagonalClass_point_evaluation (hE : Module.finrank ℝ E = 4)
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u) (x : X) :
    singularModuleEvaluation (ZMod 2) 4
      (singularModuleCohomologyMap (ZMod 2) 4 ((ContinuousMap.const X x).prodMk (.id X))
        (hE ▸ modTwoDiagonalClass I X)) (integralHomologyModTwoMap X 4 u) = 1 := by
  rw [modTwoDiagonalClass_point_eq_topClass X I hE u hu x,
    ← modTwoTopEvaluationEquiv_singularEvaluation X u hu]
  exact (modTwoTopEvaluationEquiv X u hu).apply_symm_apply 1

end Smoothability

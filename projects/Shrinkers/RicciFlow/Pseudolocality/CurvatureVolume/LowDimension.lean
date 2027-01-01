/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.CurvatureVolume.Statements
import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat

/-! # Explicit zero- and one-dimensional curvature cases -/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
namespace RicciFlow.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Full curvature vanishes in dimensions zero and one, for every actual metric. -/
theorem curvatureNorm_zero_of_finrank_le_one
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E ≤ 1) (x : M) :
    curvatureNorm g x = 0 := by
  unfold curvatureNorm
  rw [metricRm04At_eq_zero_of_finrank_le_one g hdim x,
    (normSq0S_eq_zero_iff _ _ _ _).mpr rfl, Real.sqrt_zero]

/-- No flow, connectedness, or volume assumption is necessary in low dimensions. -/
theorem curvatureVolumeEstimate_of_finrank_le_one
    (g : ℝ → SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E ≤ 1)
    (p : M) (t₀ T r ε : ℝ) : CurvatureVolumeEstimate g p t₀ T r ε := by
  intro t _ x _
  rw [curvatureNorm_zero_of_finrank_le_one _ hdim]
  exact div_nonneg zero_le_one (sq_nonneg _)

end RicciFlow.Pseudolocality

universe u v w
namespace RicciFlow.Pseudolocality

/-- The complete curvature-volume contract is unconditional in dimensions
zero and one; the universal choices epsilon=1 and delta=1/2 suffice. -/
theorem completeCurvatureVolumePseudolocality_low_dimension {n : ℕ} (hn : n ≤ 1) :
    CompleteCurvatureVolumePseudolocality.{u, v, w} n := by
  refine ⟨1, 1 / 2, by norm_num, le_rfl, by norm_num, by norm_num, ?_⟩
  intro E _ _ _ H _ I _ M _ _ _ _ _ _ hdim g p t₀ T r _ _ _ _ _ _
  exact curvatureVolumeEstimate_of_finrank_le_one g (hdim.trans_le hn) p t₀ T r 1

/-- The closed low-dimensional contract has no extra completeness or cap premise. -/
theorem closedCurvatureVolumePseudolocality_low_dimension {n : ℕ} (hn : n ≤ 1) :
    ClosedCurvatureVolumePseudolocality.{u, v, w} n := by
  refine ⟨1, 1 / 2, by norm_num, le_rfl, by norm_num, by norm_num, ?_⟩
  intro E _ _ _ H _ I _ M _ _ _ _ _ _ hdim g p t₀ T r _ _ _ _
  exact curvatureVolumeEstimate_of_finrank_le_one g (hdim.trans_le hn) p t₀ T r 1

end RicciFlow.Pseudolocality

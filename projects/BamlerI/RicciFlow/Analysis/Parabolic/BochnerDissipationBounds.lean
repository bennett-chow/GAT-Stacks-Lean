/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.BochnerDissipation
/-! # Pointwise super-Ricci Bochner bounds

The actual physical interior metric derivative makes the non-Hessian
production nonnegative. No heat-kernel existence or PDE is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
/-- Super-Ricci bounds the actual Hessian term by the full actual Bochner production. -/
theorem two_hessian_norm_sq_le_heatBochnerDissipation
    (g : ℝ → SmoothRiemannianMetric I M) {s t r : ℝ} (u : ℝ → M → ℝ)
    (hr : r ∈ Ioo s t)
    (hSR : ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r) (y : M) :
    2 * normSq0S (g r) y 2 (hessTensorAt (g r) (u r) y) ≤
      heatBochnerDissipation g s t u r y := by
  unfold heatBochnerDissipation
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
  linarith only [hSR y (gradientFun (g r) (u r) y)]
/-- Actual Bochner production is nonnegative on the physical interior. -/
theorem heatBochnerDissipation_nonneg
    (g : ℝ → SmoothRiemannianMetric I M) {s t r : ℝ} (u : ℝ → M → ℝ)
    (hr : r ∈ Ioo s t)
    (hSR : ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r) (y : M) :
    0 ≤ heatBochnerDissipation g s t u r y := by
  apply le_trans _ (two_hessian_norm_sq_le_heatBochnerDissipation g u hr hSR y)
  exact mul_nonneg (by norm_num) (normSq0S_nonneg (g r) y 2 _)
end RicciFlow.Analysis.Heat.Evolving

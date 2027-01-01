/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.GradientNorm
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # The Hessian trace estimate under any finite measure -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The intrinsic Hessian trace inequality integrates under any finite
Borel measure on a compact manifold, without a density or flow assumption. -/
theorem integral_laplacian_sq_le_dim_mul_hessian
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (μ : Measure M) [IsFiniteMeasure μ] :
    (∫ x, (laplacian (LeviCivita g) g u x) ^ 2 ∂μ) ≤
      (Module.finrank ℝ E : ℝ) * ∫ x, normSq0S g x 2 (hessTensorAt g u x) ∂μ := by
  have hi : Integrable (fun x => (laplacian (LeviCivita g) g u x) ^ 2) μ :=
    ((contMDiff_laplacian_leviCivita g hu).continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hh : Integrable (fun x => normSq0S g x 2 (hessTensorAt g u x)) μ :=
    (normSq_hessTensorAt_contMDiff g hu).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb := integral_mono hi (hh.const_mul (Module.finrank ℝ E : ℝ))
    (laplacian_sq_le_dim_mul_normSq_hessTensorAt g hu)
  simpa only [integral_const_mul] using hb

end DifferentialGeometry.Geometry.Operator

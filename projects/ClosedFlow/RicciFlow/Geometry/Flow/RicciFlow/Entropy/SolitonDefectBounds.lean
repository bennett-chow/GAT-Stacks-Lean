/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Curvature.RicciHessianCoercivity

/-! # Upper bounds for the intrinsic Ricci-Hessian soliton defect -/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- An upper bound for the shifted Ricci-Hessian square, for every real
shift and potential, including dimension zero. -/
theorem ricciHessian_shift_normSq_le
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (c : ℝ) (x : M) :
    normSq0S g x 2 (metricRicciAt g x + hessTensorAt g f x - c • metricTensor0S g x) ≤
      4 * (normSq0S g x 2 (hessTensorAt g f x) + normSq0S g x 2 (metricRicciAt g x)) +
        2 * c ^ 2 * (Module.finrank ℝ E : ℝ) := by
  have hmetric : normSq0S g x 2 (metricTensor0S g x) = (Module.finrank ℝ E : ℝ) := by
    simpa only [normSq0S_eq_inner, metricTracePair0SAt] using metricTracePair0SAt_metric g x
  have hadd := normSq0S_add_le g x 2 (metricRicciAt g x) (hessTensorAt g f x)
  have hsub := normSq0S_sub_le g x 2 (metricRicciAt g x + hessTensorAt g f x)
    (c • metricTensor0S g x)
  rw [normSq0S_smul, hmetric] at hsub
  linarith only [hadd, hsub]

/-- At every positive backward scale, the tensor soliton energy is
controlled by curvature/Hessian energy and a dimensional reciprocal-time term. -/
theorem ricciHessian_soliton_energy_le
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) {τ : ℝ} (hτ : 0 < τ) (x : M) :
    τ * normSq0S g x 2 (metricRicciAt g x + hessTensorAt g f x -
      (1 / (2 * τ)) • metricTensor0S g x) ≤
      4 * τ * (normSq0S g x 2 (hessTensorAt g f x) + normSq0S g x 2 (metricRicciAt g x)) +
        (Module.finrank ℝ E : ℝ) / τ := by
  have hh := mul_le_mul_of_nonneg_left
    (ricciHessian_shift_normSq_le g f (1 / (2 * τ)) x) hτ.le
  have heq : τ * (2 * (1 / (2 * τ)) ^ 2 * (Module.finrank ℝ E : ℝ)) =
      (Module.finrank ℝ E : ℝ) / (2 * τ) := by field_simp [hτ.ne']
  rw [mul_add, heq] at hh
  have hn : 0 ≤ (Module.finrank ℝ E : ℝ) / τ := div_nonneg (Nat.cast_nonneg _) hτ.le
  have hhalf : (Module.finrank ℝ E : ℝ) / (2 * τ) =
      ((Module.finrank ℝ E : ℝ) / τ) / 2 := by ring
  rw [hhalf] at hh
  nlinarith only [hh, hn]

end DifferentialGeometry.PDE.RicciFlow.Entropy

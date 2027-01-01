/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Submanifold.Gauss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pointwise calculations for the first singular time of a surface flow

The curvature formula uses the Gauss equation. The other results are
scalar calculations with the hypotheses displayed in each statement.
-/

open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry

namespace RicciFlow.MeanCurvature

section Gauss

variable {EN HN N E H M : Type*}
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The intrinsic curvature term in the integral estimate for the full shape operator. -/
-- BEGIN READER gauss_turning
theorem gauss_turning [T2Space N] [T2Space M]
    {g : SmoothRiemannianMetric IN N} {G : SmoothRiemannianMetric I M} {f : N → M}
    (hf : ContMDiff IN I ∞ f)
    (hmetric : ∀ (x : N) (u v : TangentSpace IN x),
      G.inner (f x) (mfderiv IN I f x u) (mfderiv IN I f x v) = g.inner x u v)
    (a : N) (X Y : TangentSpace IN a) (ν : TangentSpace I (f a)) (k l : ℝ)
    (hflat : Curvature.metricRm04StandardAt G (f a)
      (mfderiv IN I f a X) (mfderiv IN I f a Y)
      (mfderiv IN I f a Y) (mfderiv IN I f a X) = 0)
    (hunit : G.inner (f a) ν ν = 1)
    (hx : secondFundamentalFormAmbientAt g G f a X X = (-k) • ν)
    (hy : secondFundamentalFormAmbientAt g G f a Y Y = (-l) • ν)
    (hxy : secondFundamentalFormAmbientAt g G f a X Y = 0) :
    k ^ 2 + l ^ 2 = (k + l) ^ 2 - 2 * Curvature.metricRm04StandardAt g a X Y Y X := by
  rw [gauss_equation_of_inner_map hf hmetric, hflat, hx, hy, hxy, map_zero,
    zero_apply, (G.inner (f a)).map_smul,
    smul_apply, (G.inner (f a) ν).map_smul, hunit]
  simp
  ring
-- END READER gauss_turning

end Gauss

/-- The gain after tracing the logarithmic Hessian along paired bases. -/
-- BEGIN READER separation_gain
theorem separation_gain (c : ℝ) (hc : 0 ≤ c) (hu : c ≤ 1) :
    0 ≤ 2 * (1 - c ^ 2) - 2 * (1 - c) := by
  rw [show 2 * (1 - c ^ 2) - 2 * (1 - c) = 2 * c * (1 - c) by ring]
  exact mul_nonneg (mul_nonneg (by norm_num) hc) (sub_nonneg.mpr hu)
-- END READER separation_gain

/-- Add the integrated heat variation and the two integrated Bochner terms.
The normal derivatives a and b are independent. -/
-- BEGIN READER two_sided_flux
theorem two_sided_flux (a b u z v g h : ℝ) :
    (2 * a * (-u + v * a) + v * (g - a ^ 2)) + (2 * b * (-z - v * b) - v * (g - b ^ 2)) +
    (2 * a * u - v * a ^ 2 - h) + (2 * b * z + v * b ^ 2 + h) = 0 := by
  ring
-- END READER two_sided_flux

/-- In two principal directions the failure of isotropy has a trace factor. -/
-- BEGIN READER turning_trace
theorem turning_trace (k l p q : ℝ) :
    (k * p) ^ 2 + (l * q) ^ 2 - (k ^ 2 + l ^ 2) * (p ^ 2 + q ^ 2)/2 =
      (k + l) * (k - l) * (p ^ 2 - q ^ 2)/2 := by
  ring
-- END READER turning_trace

/-- Substitute the angular ODE and keep both geometric errors visible. -/
-- BEGIN READER angular_energy
theorem angular_energy (z A r t a b c w : ℝ)
    (ode : (1 - z ^ 2) * b - 2 * z * a = w - (1 - z ^ 2) * c ^ 2) :
    c ^ 2 * ((1 - z ^ 2) * A/2 + t) =
      (a * (A * z + r) - b * ((1 - z ^ 2) * A/2 + t)) + w * A/2 - a * r + (b + c ^ 2) * t := by
  rw [show w = (1 - z ^ 2) * b - 2 * z * a + (1 - z ^ 2) * c ^ 2 by linarith]
  ring
-- END READER angular_energy

/-- The bad set on which two bounded colors differ by more than 1/4. -/
-- BEGIN READER label_defect
theorem label_defect (f g : ℝ) (hf : f ^ 2 ≤ 1) (hg : g ^ 2 ≤ 1)
    (h : 1 / 16 ≤ (f - g) ^ 2) : 1 ≤ 32 * (1 - f * g) := by
  linarith
-- END READER label_defect

end RicciFlow.MeanCurvature

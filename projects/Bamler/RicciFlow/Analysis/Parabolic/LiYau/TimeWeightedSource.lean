/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LiYau.QuadraticSource
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs

/-! # Time weighting of the quadratic trace source -/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Parabolic

/-- Clear the positive dimensional denominators in the coercive source. -/
theorem trace_source_coercive_scaled {n B Q R P : ℝ} (hn : 0 < n)
    (hQ : 0 ≤ Q) (hB : 2 * |R| ≤ B)
    (hP : P ≤ -(B + Q + R) ^ 2 / (2 * n)) :
    8 * n * P ≤ -B ^ 2 - 4 * B * Q := by
  have h := trace_source_coercive hn hQ hB hP
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 8 * n by positivity)
  field_simp at hm
  nlinarith only [hm]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Multiplication by elapsed time removes any initial trace bound from the
quadratic maximum argument. All spatial operations use the actual same metric. -/
theorem time_weighted_trace_source
    (g : SmoothRiemannianMetric I M) (B : ℝ → M → ℝ) (t : ℝ) (x : M)
    (V : TangentSpace I x) (hBt : DifferentiableAt ℝ (fun s => B s x) t)
    (hBs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (B t)) {n : ℝ}
    (hsource : 8 * n * (deriv (fun s => B s x) t -
      laplacian (LeviCivita g) g (B t) x +
      2 * g.inner x V (gradientFun g (B t) x)) ≤
      -(B t x) ^ 2 - 4 * B t x * g.inner x V V) :
    let w := fun s y => s * B s y
    8 * n * t * (deriv (fun s => w s x) t - laplacian (LeviCivita g) g (w t) x +
      2 * g.inner x V (gradientFun g (w t) x)) ≤
      8 * n * w t x - (w t x) ^ 2 - 4 * t * w t x * g.inner x V V := by
  dsimp only
  have hd := ((hasDerivAt_id t).mul hBt.hasDerivAt).deriv
  change deriv (fun s => s * B s x) t = _ at hd
  rw [hd]
  have hl := laplacian_const_smul (LeviCivita g) g t
    (hBs.mdifferentiable (by simp)) (gradientFun_mdiffAt g hBs x)
  change laplacian (LeviCivita g) g (fun y => t * B t y) x =
    t * laplacian (LeviCivita g) g (B t) x at hl
  rw [hl]
  have hg := gradientFun_const_smul g t (hBs.mdifferentiable (by simp) x)
  change gradientFun g (fun y => t * B t y) x = t • gradientFun g (B t) x at hg
  rw [hg]
  simp only [map_smul, smul_eq_mul, id_eq, one_mul]
  have hm := mul_le_mul_of_nonneg_left hsource (sq_nonneg t)
  nlinarith only [hm]

end RicciFlow.Analysis.Parabolic

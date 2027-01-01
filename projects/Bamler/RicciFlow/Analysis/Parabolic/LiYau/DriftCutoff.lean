/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LiYau.QuadraticSource
import DifferentialGeometry.Analysis.Parabolic.Operator

/-! # Cutoff errors with an unbounded logarithmic drift -/
set_option autoImplicit false
noncomputable section
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The drift contribution to the cutoff is absorbed by its gradient-ratio
bound and a matching energy term. The drift is not required to be bounded. -/
theorem logarithmic_drift_cutoff_error
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (V : ℝ → (x : M) → TangentSpace I x) (q : ℝ → M → ℝ)
    (T t : ℝ) (x : M) {n δ ε : ℝ} (hn : 0 < n) (hq : 0 < q t x)
    (hop : parabolicOperatorWithDrift G T (fun _ y => (0 : TangentSpace I y)) q t x ≤ δ)
    (hgrad : (G.metric t).inner x (gradientFun (G.metric t) (q t) x)
      (gradientFun (G.metric t) (q t) x) ≤ ε * q t x) :
    2 * n * parabolicOperatorWithDrift G T (fun s y => (-2 : ℝ) • V s y) q t x ≤
      2 * n * δ + q t x * (G.metric t).inner x (V t x) (V t x) + 4 * n ^ 2 * ε := by
  have hy := metric_inner_young (G.metric t) x (V t x)
    (gradientFun (G.metric t) (q t) x) (div_pos hq (by positivity : 0 < 2 * n))
  have he : parabolicOperatorWithDrift G T (fun s y => (-2 : ℝ) • V s y) q t x =
      parabolicOperatorWithDrift G T (fun _ y => (0 : TangentSpace I y)) q t x +
        2 * (G.metric t).inner x (V t x) (gradientFun (G.metric t) (q t) x) := by
    simp only [parabolicOperatorWithDrift, heatOperatorWithDrift, driftTerm, gradientAt,
      map_smul, smul_apply, smul_eq_mul, map_zero, zero_apply]
    ring
  rw [he]
  have hy' := mul_le_mul_of_nonneg_left hy (show 0 ≤ 2 * n * q t x by positivity)
  have hg := mul_le_mul_of_nonneg_left hgrad (show 0 ≤ 4 * n ^ 2 by positivity)
  have ho := mul_le_mul_of_nonneg_left hop (show 0 ≤ 2 * n * q t x by positivity)
  field_simp at hy'
  apply (mul_le_mul_iff_right₀ hq).mp
  nlinarith only [hy', hg, ho]

end RicciFlow.Analysis.Parabolic

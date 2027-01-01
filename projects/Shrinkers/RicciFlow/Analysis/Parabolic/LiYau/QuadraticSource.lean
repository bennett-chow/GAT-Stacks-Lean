/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LiYau.TraceSquare

/-! # The quadratic source and absorption of an unbounded drift -/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Parabolic

/-- Above twice the scalar-curvature size, the trace square controls both
quadratic growth and the energy-weighted linear term. -/
theorem trace_square_coercive {B Q R : ℝ} (hQ : 0 ≤ Q) (hB : 2 * |R| ≤ B) :
    B ^ 2 / 4 + B * Q ≤ (B + Q + R) ^ 2 := by
  have hR := (abs_le.mp (le_refl |R|)).1
  have hB0 : 0 ≤ B := (mul_nonneg (by norm_num) (abs_nonneg R)).trans hB
  have hlow : B / 2 + Q ≤ B + Q + R := by linarith
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ B / 2 + Q) hlow 2
  nlinarith only [hsq, sq_nonneg Q]

/-- The negative trace-square source contains the mixed energy damping
needed to absorb an unbounded logarithmic gradient. -/
theorem trace_source_coercive {n B Q R P : ℝ} (hn : 0 < n)
    (hQ : 0 ≤ Q) (hB : 2 * |R| ≤ B)
    (hP : P ≤ -(B + Q + R) ^ 2 / (2 * n)) :
    P ≤ -B ^ 2 / (8 * n) - B * Q / (2 * n) := by
  have hs := trace_square_coercive hQ hB
  have hp := (le_div_iff₀ (by positivity : 0 < 2 * n)).mp hP
  apply (le_sub_iff_add_le).mpr
  apply (le_div_iff₀ (by positivity : 0 < 8 * n)).mpr
  field_simp
  nlinarith only [hs, hp]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- Young's inequality for the actual metric, with an arbitrary positive
coefficient. It does not assume a global bound on either vector field. -/
theorem metric_inner_young (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) {a : ℝ} (ha : 0 < a) :
    2 * g.inner x v w ≤ a * g.inner x v v + g.inner x w w / a := by
  have h := metric_inner_self_nonneg g x (a • v - w)
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul] at h
  rw [g.symm x w v] at h
  have hd : 2 * g.inner x v w - a * g.inner x v v ≤ g.inner x w w / a := by
    apply (le_div_iff₀ ha).mpr
    nlinarith only [h]
  linarith only [hd]

end RicciFlow.Analysis.Parabolic

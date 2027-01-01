/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.AnnularImprovement
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling

/-! # Normalization of a tensor modulo the Ricci mode

In the proof of Zhao–Zhu, Theorem 4.3, the metric is multiplied by `r⁻¹`
and the corrected tensor by `(r d)⁻¹`, where `d` is the positive optimal
outer error. Ricci as a covariant two-tensor is invariant under the metric
homothety. Consequently, a coefficient `b` in the rescaled metric corresponds
to `c + r*d*b` in the original metric. -/

noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle

namespace BryantLaw

private theorem normalized_sub_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (H K : V) (c b R d : ℝ) (hd : d ≠ 0) :
    d⁻¹ • (H - c • K) - b • (R • K) = d⁻¹ • (H - (c + R*d*b) • K) := by
  simp only [smul_sub, add_smul, smul_add, smul_smul]
  rw [show d⁻¹ * (R * d * b) = b * R by field_simp]
  abel

/-- The optimal error on a rescaled level is exactly the ratio of level errors.
This identity allows the comparison coefficient to vary with the blow-down. -/
theorem modeError_normalized {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H K : V) (c : ℝ) {R d : ℝ} (hR : 0 < R) (hd : 0 < d) :
    modeError (d⁻¹ • (H - c • K)) (R • K) = modeError H K / d := by
  let u := bestCoefficient H K
  let v := bestCoefficient (d⁻¹ • (H - c • K)) (R • K)
  have hnorm (b : ℝ) : ‖d⁻¹ • (H - c • K) - b • (R • K)‖ =
      ‖H - (c+R*d*b) • K‖ / d := by
    rw [normalized_sub_smul H K c b R d hd.ne', norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), div_eq_inv_mul]
  apply le_antisymm
  · apply (modeError_le _ _ ((u-c)/(R*d))).trans
    rw [hnorm, show c+R*d*((u-c)/(R*d)) = u by field_simp; ring]
    rfl
  · exact (div_le_div_of_nonneg_right (modeError_le H K (c+R*d*v)) hd.le).trans_eq (hnorm v).symm

/-- Pointwise scaling identity in the actual rescaled metric, including the
coefficient of the intrinsic Ricci tensor at the same point. -/
theorem normSq_rescaled_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {J : Type*} [TopologicalSpace J] {I : ModelWithCorners ℝ E J}
    {M : Type*} [TopologicalSpace M] [ChartedSpace J M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (p : M) (H : Tensor0SSpace 2 I p)
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (c b : ℝ) :
    let g' := scaleMetric R⁻¹ (inv_pos.mpr hR) g
    normSq0S g' p 2 ((R*d)⁻¹ • (H - c • metricRicciAt g p) - b • metricRicciAt g' p) =
      d⁻¹ ^ 2 * normSq0S g p 2 (H - (c + R*d*b) • metricRicciAt g p) := by
  dsimp only
  rw [metricRicciAt_scaleMetric, normSq0S_two_scale]
  have he : (R*d)⁻¹ • (H - c • metricRicciAt g p) - b • metricRicciAt g p =
      (R*d)⁻¹ • (H - (c + R*d*b) • metricRicciAt g p) := by
    simpa using normalized_sub_smul H (metricRicciAt g p) c b 1 (R*d) (mul_pos hR hd).ne'
  rw [he, normSq0S_smul]
  field_simp

end BryantLaw

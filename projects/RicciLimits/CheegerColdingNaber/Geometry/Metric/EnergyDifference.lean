/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.GradientGramDerivative

/-! A tunable energy-difference estimate for the actual Riemannian metric. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Actual energy densities differ by a small multiple of the reference energy
and a controlled multiple of the squared metric difference. -/
theorem abs_metric_energy_sub_le (g : SmoothRiemannianMetric I M)
    (x : M) (u v : TangentSpace I x) {t : ℝ} (ht : 0 < t) :
    |g.inner x u u - g.inner x v v| ≤
      (1 + 1 / t) * g.inner x (u - v) (u - v) + t * g.inner x v v := by
  let d := u - v
  have hD := metric_inner_self_nonneg g x d
  have hp := metric_inner_self_nonneg g x (d + t • v)
  have hm := metric_inner_self_nonneg g x (d - t • v)
  simp only [map_add, map_sub, map_smul, _root_.add_apply, _root_.sub_apply,
    _root_.smul_apply, smul_eq_mul, g.symm x v d] at hp hm
  have hid : g.inner x u u - g.inner x v v = g.inner x d d + 2 * g.inner x d v := by
    dsimp only [d]
    simp only [map_sub, _root_.sub_apply, g.symm x v u]
    ring
  rw [hid]
  apply (mul_le_mul_iff_right₀ ht).mp
  have hden : t * ((1 + 1 / t) * g.inner x d d + t * g.inner x v v) =
      (t + 1) * g.inner x d d + t ^ 2 * g.inner x v v := by field_simp [ht.ne']
  change t * |g.inner x d d + 2 * g.inner x d v| ≤
    t * ((1 + 1 / t) * g.inner x d d + t * g.inner x v v)
  rw [hden]
  conv_lhs => rw [← abs_of_pos ht, ← abs_mul]
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg ht.le hD]
end DifferentialGeometry

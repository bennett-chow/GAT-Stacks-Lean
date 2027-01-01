import Continuation.SignatureNormalDensity.Smooth

/-! Normalized Jacobian of the unchanged original exponential chart. -/
noncomputable section

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open NormalCoordinates
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space (TangentBundle I M)]

def normalJacobian (g : SmoothRiemannianMetric I M) (p : M) (v : E) : ℝ :=
  normalChartDensity g p v / normalChartDensity g p 0

private theorem normalChartDensity_pos_zero (g : SmoothRiemannianMetric I M) (p : M) :
    0 < normalChartDensity g p 0 :=
  paramDensity_pos g (expMapDiffeo g p) (zero_mem_expMapDiffeo_source g p)

theorem normalJacobian_zero (g : SmoothRiemannianMetric I M) (p : M) :
    normalJacobian g p 0 = 1 :=
  div_self (normalChartDensity_pos_zero g p).ne'

theorem normalJacobian_pos (g : SmoothRiemannianMetric I M) (p : M) {v : E}
    (hv : v ∈ (expMapDiffeo g p).source) : 0 < normalJacobian g p v :=
  div_pos (paramDensity_pos g (expMapDiffeo g p) hv) (normalChartDensity_pos_zero g p)

theorem contDiffOn_normalJacobian (g : SmoothRiemannianMetric I M) (p : M) :
    ContDiffOn ℝ ∞ (normalJacobian g p) (Metric.ball 0 (expMapC2Radius g p)) :=
  (contDiffOn_normalChartDensity g p).div_const (normalChartDensity g p 0)

theorem contDiffAt_normalJacobian_zero (g : SmoothRiemannianMetric I M) (p : M) :
    ContDiffAt ℝ ∞ (normalJacobian g p) 0 :=
  (contDiffAt_normalChartDensity_zero g p).div_const (normalChartDensity g p 0)

theorem normalJacobian_inv_sqrt_zero (g : SmoothRiemannianMetric I M) (p : M) :
    (Real.sqrt (normalJacobian g p 0))⁻¹ = 1 := by
  rw [normalJacobian_zero, Real.sqrt_one, inv_one]

theorem contDiffOn_normalJacobian_inv_sqrt
    (g : SmoothRiemannianMetric I M) (p : M) :
    ContDiffOn ℝ ∞ (fun v => (Real.sqrt (normalJacobian g p v))⁻¹)
      (Metric.ball 0 (expMapC2Radius g p)) := by
  have hpos : ∀ v ∈ Metric.ball (0 : E) (expMapC2Radius g p), 0 < normalJacobian g p v :=
    fun v hv => normalJacobian_pos g p
      (mem_expMapDiffeo_source_of_norm_lt_radius g p (by simpa using hv))
  exact ((contDiffOn_normalJacobian g p).sqrt (fun v hv => (hpos v hv).ne')).inv
    (fun v hv => Real.sqrt_ne_zero'.mpr (hpos v hv))

theorem contDiffAt_normalJacobian_inv_sqrt_zero
    (g : SmoothRiemannianMetric I M) (p : M) :
    ContDiffAt ℝ ∞ (fun v => (Real.sqrt (normalJacobian g p v))⁻¹) 0 :=
  (contDiffOn_normalJacobian_inv_sqrt g p).contDiffAt
    (Metric.ball_mem_nhds 0 (expMapC2Radius_pos g p))

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

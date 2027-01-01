/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalVolumeRatio

/-! Sharp concentric normalized Riemannian ball masses. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]


open Integral.Measure Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers
open scoped ProbabilityTheory
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The basepoint-centered normalized mass has the sharp model-volume ratio. -/
theorem cond_riemannianBall_concentric_lower_bound_of_local_ricci
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {q R r : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hrR : r ≤ R)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    ENNReal.ofReal
      (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r /
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R) ≤
      (riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]
        (riemannianBallOf g o r) := by
  let μ := riemannianVolumeMeasure I M g
  let A := riemannianBallOf g o R
  let B := riemannianBallOf g o r
  have hR : 0 < R := hr.trans_le hrR
  have hBA : B ⊆ A := by
    intro x hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal hrR)
  let v := hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r
  let V := hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R
  have hv : 0 < v := hyperbolicRadialVolume_pos hq hr
  have hV : 0 < V := hyperbolicRadialVolume_pos hq hR
  let c := ENNReal.ofReal (v / V)
  let D := ENNReal.ofReal (V / v)
  have hcD : c * D = 1 := by
    dsimp [c, D]
    rw [← ENNReal.ofReal_mul (by positivity)]
    have heq : v / V * (V / v) = 1 := by field_simp
    rw [heq, ENNReal.ofReal_one]
  have hratio : μ A ≤ D * μ B :=
    riemannianBallOf_volume_le_hyperbolic_ratio g hg o hq hr hrR
      hRic
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hAopen : IsOpen A := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hA0 : μ A ≠ 0 := hAopen.measure_ne_zero μ ⟨o, by
    change riemannianEDistOf g o o < ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hR⟩
  have hAfin : μ A ≠ ⊤ := ne_of_lt
    ((measure_mono (show A ⊆ riemannianClosedBallOf g o R from
      fun z hz => (show riemannianEDistOf g o z < ENNReal.ofReal R from hz).le)).trans_lt
      (hg.closedEBall_isCompact o R).measure_lt_top)
  change c ≤ μ[|A] B
  rw [ProbabilityTheory.cond_apply hAopen.measurableSet, inter_eq_right.mpr hBA]
  calc
    c = c * ((μ A)⁻¹ * μ A) := by rw [ENNReal.inv_mul_cancel hA0 hAfin, mul_one]
    _ ≤ c * ((μ A)⁻¹ * (D * μ B)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl hratio)
    _ = (μ A)⁻¹ * μ B := by
      calc
        _ = (c * D) * ((μ A)⁻¹ * μ B) := by ac_rfl
        _ = _ := by rw [hcD, one_mul]

/-- The basepoint-centered normalized mass has the sharp model-volume ratio. -/
theorem cond_riemannianBall_concentric_lower_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {q R r : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hrR : r ≤ R)
    (hRic : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    ENNReal.ofReal
      (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r /
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R) ≤
      (riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]
        (riemannianBallOf g o r) := by
  exact cond_riemannianBall_concentric_lower_bound_of_local_ricci g hg o hq hr hrR
    (ricciBoundedBelowOn_of_global hRic)

end DifferentialGeometry

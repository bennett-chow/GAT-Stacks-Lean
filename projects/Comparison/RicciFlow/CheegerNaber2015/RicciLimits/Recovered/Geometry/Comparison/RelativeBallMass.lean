/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Metric.BallIntersection
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalVolumeRatio

/-! Uniform relative small-ball masses inside closed Riemannian balls. -/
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

/-- A uniform Ricci lower bound gives a positive, scale-explicit lower bound
for the normalized mass of every ball centered in the closed reference ball. -/
theorem cond_riemannianBall_ball_lower_bound_of_local_ricci
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {q R r : ℝ} (hq : 0 ≤ q) (hR : 0 < R) (hr : 0 < r)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (3 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {x : M} (hx : x ∈ riemannianClosedBallOf g o R) :
    ENNReal.ofReal
      (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (min r R / 4) /
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (2 * R)) ≤
      (riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]
        (riemannianBallOf g x r) := by
  let μ := riemannianVolumeMeasure I M g
  let A := riemannianBallOf g o R
  let B := riemannianBallOf g x r
  let s : ℝ := min r R / 4
  have hs : 0 < s := div_pos (lt_min hr hR) (by norm_num)
  obtain ⟨y, hy⟩ := exists_riemannianBall_subset_inter_of_mem_closedBall g hg o hR hr hx
  have hymem : y ∈ A := (hy (by
    change riemannianEDistOf g y y < ENNReal.ofReal s
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hs)).1
  have hAouter : A ⊆ riemannianBallOf g y (2 * R) := by
    intro z hz
    change riemannianEDistOf g y z < ENNReal.ofReal (2 * R)
    have hyo : riemannianEDistOf g y o < ENNReal.ofReal R := by
      rw [riemannianEDistOf_comm]
      exact hymem
    have hoz : riemannianEDistOf g o z < ENNReal.ofReal R := hz
    calc
      riemannianEDistOf g y z ≤ riemannianEDistOf g y o + riemannianEDistOf g o z :=
        riemannianEDistOf_triangle g y o z
      _ < ENNReal.ofReal R + ENNReal.ofReal R := ENNReal.add_lt_add hyo hoz
      _ = ENNReal.ofReal (2 * R) := by
        rw [← ENNReal.ofReal_add hR.le hR.le]
        congr 1
        ring
  have houter : riemannianBallOf g y (2 * R) ⊆ riemannianBallOf g o (3 * R) := by
    intro z hz
    change riemannianEDistOf g o z < ENNReal.ofReal (3 * R)
    have hoy : riemannianEDistOf g o y < ENNReal.ofReal R := hymem
    calc
      riemannianEDistOf g o z ≤ riemannianEDistOf g o y + riemannianEDistOf g y z :=
        riemannianEDistOf_triangle g o y z
      _ < ENNReal.ofReal R + ENNReal.ofReal (2 * R) := ENNReal.add_lt_add hoy hz
      _ = ENNReal.ofReal (3 * R) := by
        rw [← ENNReal.ofReal_add hR.le (by positivity)]
        congr 1
        ring
  let v := hyperbolicRadialVolume q (Module.finrank ℝ E - 1) s
  let V := hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (2 * R)
  have hv : 0 < v := hyperbolicRadialVolume_pos hq hs
  have hV : 0 < V := hyperbolicRadialVolume_pos hq (by positivity)
  let c := ENNReal.ofReal (v / V)
  let D := ENNReal.ofReal (V / v)
  have hcD : c * D = 1 := by
    dsimp [c, D]
    rw [← ENNReal.ofReal_mul (by positivity)]
    have heq : v / V * (V / v) = 1 := by field_simp
    rw [heq, ENNReal.ofReal_one]
  have hratio : μ A ≤ D * μ (A ∩ B) := by
    calc
      μ A ≤ μ (riemannianBallOf g y (2 * R)) := measure_mono hAouter
      _ ≤ D * μ (riemannianBallOf g y s) :=
        riemannianBallOf_volume_le_hyperbolic_ratio g hg y hq hs
          (by dsimp [s]; have := min_le_right r R; linarith)
          (ricciBoundedBelowOn_mono houter hRic)
      _ ≤ D * μ (A ∩ B) := mul_le_mul' le_rfl (measure_mono hy)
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
  rw [ProbabilityTheory.cond_apply hAopen.measurableSet]
  calc
    c = c * ((μ A)⁻¹ * μ A) := by rw [ENNReal.inv_mul_cancel hA0 hAfin, mul_one]
    _ ≤ c * ((μ A)⁻¹ * (D * μ (A ∩ B))) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl hratio)
    _ = (μ A)⁻¹ * μ (A ∩ B) := by
      calc
        _ = (c * D) * ((μ A)⁻¹ * μ (A ∩ B)) := by ac_rfl
        _ = _ := by rw [hcD, one_mul]

/-- A uniform Ricci lower bound gives a positive, scale-explicit lower bound
for the normalized mass of every ball centered in the closed reference ball. -/
theorem cond_riemannianBall_ball_lower_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {q R r : ℝ} (hq : 0 ≤ q) (hR : 0 < R) (hr : 0 < r)
    (hRic : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {x : M} (hx : x ∈ riemannianClosedBallOf g o R) :
    ENNReal.ofReal
      (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (min r R / 4) /
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (2 * R)) ≤
      (riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]
        (riemannianBallOf g x r) := by
  exact cond_riemannianBall_ball_lower_bound_of_local_ricci g hg o hq hR hr
    (ricciBoundedBelowOn_of_global hRic) hx

end DifferentialGeometry

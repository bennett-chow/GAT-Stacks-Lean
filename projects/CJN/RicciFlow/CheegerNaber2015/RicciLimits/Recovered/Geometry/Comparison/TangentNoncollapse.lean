/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalVolumeRatio
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Count

/-! Noncollapse at bounded centers and all small tangent scales.
Source: Chow, Lectures on Differential Geometry, GSM245, chow-lecture11.tex,
Bishop-Gromov relative volume comparison theo; eq: r1r2 to be equality Bishop. -/

noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure BonnetMyers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Unit-ball noncollapse at one point gives a uniform polynomial small-ball
lower bound at every center within a fixed distance. -/
theorem riemannianBallOf_volume_lower_of_bounded_center
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o x : M) {q D v r : ℝ} (hq : 0 ≤ q) (hD : 0 ≤ D) (hv : 0 < v)
    (hr : 0 < r) (hr1 : r ≤ 1)
    (hRic : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (hcenter : (riemannianEDistOf g x o).toReal ≤ D)
    (hvol : ENNReal.ofReal v ≤ riemannianVolumeMeasure I M g (riemannianBallOf g o 1)) :
    ENNReal.ofReal (v * (r / 2) ^ Module.finrank ℝ E /
      hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (D + 2)) ≤
        riemannianVolumeMeasure I M g (riemannianBallOf g x r) := by
  let μ := riemannianVolumeMeasure I M g
  let V := hyperbolicRadialVolume q (Module.finrank ℝ E - 1)
  have hR : 0 < D + 2 := by linarith
  have hVr : 0 < V r := hyperbolicRadialVolume_pos hq hr
  have hVR : 0 < V (D + 2) := hyperbolicRadialVolume_pos hq hR
  have hinc : riemannianBallOf g o 1 ⊆ riemannianBallOf g x (D + 2) := by
    intro z hz
    have hxo : riemannianEDistOf g x o < ENNReal.ofReal (D + 1) := by
      rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g x o)]
      apply ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr
      linarith
    have ht := (riemannianEDistOf_triangle g x o z).trans_lt (ENNReal.add_lt_add hxo hz)
    change riemannianEDistOf g x z < ENNReal.ofReal (D + 2)
    convert ht using 1
    rw [← ENNReal.ofReal_add (by linarith : 0 ≤ D + 1) (by norm_num : (0 : ℝ) ≤ 1)]
    congr 1
    ring
  have hratio : ENNReal.ofReal v ≤ ENNReal.ofReal (V (D + 2) / V r) *
      μ (riemannianBallOf g x r) :=
    hvol.trans ((measure_mono hinc).trans
      (riemannianBallOf_volume_le_hyperbolic_ratio g hg x hq hr (by linarith)
        (ricciBoundedBelowOn_of_global hRic)))
  have hmodel : (r / 2) ^ Module.finrank ℝ E ≤ V r := by
    have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    simpa only [Nat.sub_add_cancel hn] using
      hyperbolicRadialVolume_ge (Module.finrank ℝ E - 1) hq hr
  calc
    _ ≤ ENNReal.ofReal (v * V r / V (D + 2)) := by
      apply ENNReal.ofReal_le_ofReal
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmodel hv.le) hVR.le
    _ = ENNReal.ofReal v / ENNReal.ofReal (V (D + 2) / V r) := by
      rw [← ENNReal.ofReal_div_of_pos (div_pos hVR hVr)]
      congr 1
      field_simp
    _ ≤ μ (riemannianBallOf g x r) := by
      apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (div_pos hVR hVr)).ne'
        ENNReal.ofReal_ne_top).mpr
      simpa only [mul_comm] using hratio
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure BonnetMyers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual tangent-scaled unit ball remains uniformly noncollapsed at
bounded source centers, for every positive scale at most one. -/
theorem tangent_scale_unit_ball_volume_lower
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o x : M) {q D v r : ℝ} (hq : 0 ≤ q) (hD : 0 ≤ D) (hv : 0 < v)
    (hr : 0 < r) (hr1 : r ≤ 1)
    (hRic : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (hcenter : (riemannianEDistOf g x o).toReal ≤ D)
    (hvol : ENNReal.ofReal v ≤ riemannianVolumeMeasure I M g (riemannianBallOf g o 1)) :
    ENNReal.ofReal (v / ((2 : ℝ) ^ Module.finrank ℝ E *
      hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (D + 2))) ≤
        riemannianVolumeMeasure I M
          (scaleMetric (r⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hr)) g)
          (riemannianBallOf (scaleMetric (r⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hr)) g) x 1) := by
  let V := hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (D + 2)
  have hV : 0 < V := hyperbolicRadialVolume_pos hq (by linarith)
  have hs := riemannianBallOf_volume_lower_of_bounded_center g hg o x hq hD hv
    hr hr1 hRic hcenter hvol
  have hscale : Real.sqrt (r⁻¹ ^ 2) * r = 1 := by
    rw [Real.sqrt_sq (inv_pos.mpr hr).le, inv_mul_cancel₀ hr.ne']
  have hball : riemannianBallOf
      (scaleMetric (r⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hr)) g) x 1 =
      riemannianBallOf g x r := by
    rw [← hscale, riemannianBallOf_scaleMetric]
  rw [volume_scaleMetric, Measure.smul_apply, smul_eq_mul, hball,
    Real.sqrt_sq (inv_pos.mpr hr).le]
  calc
    _ = ENNReal.ofReal r⁻¹ ^ Module.finrank ℝ E *
        ENNReal.ofReal (v * (r / 2) ^ Module.finrank ℝ E / V) := by
      rw [← ENNReal.ofReal_pow (inv_pos.mpr hr).le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      change v / ((2 : ℝ) ^ Module.finrank ℝ E * V) =
        (r⁻¹) ^ Module.finrank ℝ E * (v * (r / 2) ^ Module.finrank ℝ E / V)
      rw [div_pow, inv_pow]
      field_simp [hr.ne', hV.ne']
    _ ≤ _ := mul_le_mul' le_rfl hs
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

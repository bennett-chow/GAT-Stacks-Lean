/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.LocalVolumeRatio
import DifferentialGeometry.Geometry.Comparison.Volume.LocalRicci

/-! # Uniform local gradient volume factors -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Geometry.Integration DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Comparison
/-- Relative-volume factor for the closed outer ball of radius four times
the inner radius. The larger comparison ball avoids any boundary-volume premise. -/
def localGradientVolumeFactor (n : ℕ) (κ r : ℝ) : ℝ :=
  (Real.exp (-(Real.sqrt κ * ((n : ℝ) - 1) * (5 * r))) * (1 / 10 : ℝ) ^ n)⁻¹

theorem localGradientVolumeFactor_pos (n : ℕ) (κ r : ℝ) :
    0 < localGradientVolumeFactor n κ r := by
  unfold localGradientVolumeFactor
  positivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Complete local Ricci geometry gives a uniform ratio of the outer
closed ball to the positive finite inner open ball. There is no noncollapse or
injectivity assumption and no appeal to a sphere having zero volume. -/
theorem closed_outer_ball_volume_le_gradient_factor
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r)
    (hRic : ricciBoundedBelowOn g univ (-κ)) (o : M) :
    0 < (riemannianVolumeMeasure I M g).real (riemannianBallOf g o r) ∧
      (riemannianVolumeMeasure I M g).real (riemannianClosedBallOf g o (4 * r)) ≤
        localGradientVolumeFactor (Module.finrank ℝ E) κ r *
          (riemannianVolumeMeasure I M g).real (riemannianBallOf g o r) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let := riemannianVolumeMeasure_isOpenPosMeasure g
  have hopen : IsOpen (riemannianBallOf g o r) :=
    isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist g o)
      continuous_const
  have hself : o ∈ riemannianBallOf g o r := by
    change riemannianEDistOf g o o < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  have hpos : 0 < μ (riemannianBallOf g o r) := hopen.measure_pos μ ⟨o, hself⟩
  have hfinite := riemannianBall_volume_ne_top g hc o r
  refine ⟨ENNReal.toReal_pos hpos.ne' hfinite, ?_⟩
  have hnR : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) - 1 := by
    have hh : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
    linarith only [hh]
  have hnorm : ∀ y ∈ riemannianBallOf g o (5 * r), ∀ v : TangentSpace I y,
      -(((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt κ ^ 2) * g.inner y v v ≤
        ricciTensor (I := I) g y v v := by
    intro y _ v
    rw [Real.sq_sqrt hκ]
    have hh := hRic y (mem_univ y) v
    have hnκ := mul_le_mul_of_nonneg_right hnR hκ
    have hm := mul_le_mul_of_nonneg_right hnκ
      (metric_inner_self_nonneg g y v)
    nlinarith only [hh, hm]
  have hratio := (local_ball_volume_ratio_real g hc o (Real.sqrt_nonneg κ) hr
    (show r ≤ 5 * r by linarith) hnorm).2.2
  have hscale : r / (2 * (5 * r)) = (1 / 10 : ℝ) := by field_simp [hr.ne']; ring
  rw [hscale] at hratio
  have hcoef : 0 < Real.exp (-(Real.sqrt κ * ((Module.finrank ℝ E : ℝ) - 1) * (5 * r))) *
      (1 / 10 : ℝ) ^ Module.finrank ℝ E := by positivity
  have hsub : riemannianClosedBallOf g o (4 * r) ⊆ riemannianBallOf g o (5 * r) := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 5 * r)).mpr
      (by linarith))
  have houter := ENNReal.toReal_mono (riemannianBall_volume_ne_top g hc o (5 * r))
    (measure_mono hsub (μ := μ))
  apply houter.trans
  unfold localGradientVolumeFactor
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hcoef).mpr (by simpa only [mul_comm, Measure.real] using hratio)

end RicciFlow.Geometry.Comparison

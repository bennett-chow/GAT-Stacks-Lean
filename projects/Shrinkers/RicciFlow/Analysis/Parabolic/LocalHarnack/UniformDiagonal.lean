/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalHarnack.Diagonal
import RicciFlow.Geometry.Comparison.InverseInnerVolume
import RicciFlow.Geometry.Comparison.FixedCenterVolumeScale

/-! # Uniform diagonal bound from the original local Ricci geometry -/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis.HeatEquation
open RicciFlow.Geometry.Comparison RicciFlow.Geometry.Metric
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual local Ricci geometry supplies a uniform diagonal bound with the
original reference-ball volume. The effective dimension d may exceed n. -/
theorem local_heatKernel_uniform_diagonal
    (g : SmoothRiemannianMetric I M) (hn : 2 ≤ Module.finrank ℝ E)
    {t κ r : ℝ} (ht : 0 < t) (hκ : 0 ≤ κ) (hr : 0 < r) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * r)) (-κ))
    (hscale : (2 * t) * (κ + ((r / 2)⁻¹) ^ 2) ≤ 1)
    (hradius : Real.sqrt t ≤ r / 2) (x : M) (hx : x ∈ riemannianBallOf g o r)
    (d : ℕ) (hd : Module.finrank ℝ E ≤ d) :
    heatKernel g t x x ≤
      ((2 : ℝ) ^ localLiYauConstant (Module.finrank ℝ E) * Real.exp (1 / 2) *
        (Real.exp (Real.sqrt κ * ((Module.finrank ℝ E : ℝ) - 1) * (5 * r / 2)) *
          (12 * r) ^ d / (riemannianVolumeMeasure I M g).real (riemannianBallOf g o r))) *
            t ^ (-(d : ℝ) / 2) := by
  have hxouter : riemannianBallOf g x (2 * (r / 2)) ⊆
      riemannianBallOf g o (2 * r) := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), two_mul] using
      ball_subset_of_center_mem g o x hr.le hr.le hx
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hh := local_heatKernel_diagonal_volume_bound g hn ht hκ (half_pos hr)
    hsqrt hradius x (fun y hy => hRic y (hxouter hy)) hscale
  have hcoef : -( ((Module.finrank ℝ E : ℝ) - 1) * (Real.sqrt κ) ^ 2) ≤ -κ := by
    rw [Real.sq_sqrt hκ]
    have hn' : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
    nlinarith
  have hv := inverse_inner_ball_volume g (RiemannianMetricComplete.of_compact g)
    o x (Real.sqrt_nonneg κ) hr hsqrt (hradius.trans (by linarith)) hx
    (fun y hy v => (mul_le_mul_of_nonneg_right hcoef (metric_inner_self_nonneg g y v)).trans
      (hRic y hy v)) d hd
  have he : (Real.sqrt t) ^ 2 / (2 * t) = (1 / 2 : ℝ) := by
    rw [Real.sq_sqrt ht.le]
    field_simp
  rw [he] at hh
  have hC : 0 ≤ (2 : ℝ) ^ localLiYauConstant (Module.finrank ℝ E) * Real.exp (1 / 2) :=
    by positivity
  have hb := mul_le_mul_of_nonneg_left hv hC
  rw [div_eq_mul_one_div] at hh
  refine hh.trans ?_
  calc
    _ ≤ _ := hb
    _ = _ := by
      rw [div_eq_mul_one_div _ ((Real.sqrt t) ^ d), inverse_sqrt_radius_power d ht]
      ring

end RicciFlow.Analysis.Parabolic

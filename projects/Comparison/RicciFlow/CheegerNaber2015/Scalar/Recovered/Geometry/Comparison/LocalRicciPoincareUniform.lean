/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalPoincare
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.HyperbolicDimension
import RicciFlow.CheegerNaber2015.Scalar.Recovered.MeasureTheory.NestedMean
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability

/-! Uniform small-scale Poincare and comparisons of actual nested ball means. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry.Analysis
/-- A dimension-only normalized L1 Poincare factor for radii at most one sixth. -/
def localRicciPoincareBound (n : ℕ) : ℝ :=
  4 * 2 ^ (n - 1) * (Real.exp ((n - 1 : ℕ) : ℝ)) ^ 2 * 3 ^ n

/-- The dimensional Poincare factor is strictly positive. -/
theorem local_ricci_poincare_bound_pos (n : ℕ) : 0 < localRicciPoincareBound n := by
  unfold localRicciPoincareBound
  positivity
end DifferentialGeometry.Analysis
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Riemannian.VolumeComparison Integral.Measure
  Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A single dimensional constant controls actual normalized mean oscillation
at every small radius. No volume lower bound or global Ricci bound is assumed. -/
theorem integral_cond_abs_sub_ball_average_le_uniform_gradient
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 6)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 1)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (riemannianBallOf g o 1)) :
    (∫ x, |f x - ∫ y, f y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]|
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]) ≤
      localRicciPoincareBound (Module.finrank ℝ E) * r *
        ∫ y, Real.sqrt (normGradSqFun g f y)
          ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (3 * r)] := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let n := Module.finrank ℝ E
  let m : ℝ := ((n - 1 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g o (3 * r))
      (((n - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
    intro x hx v
    have hh := hRic x (riemannianBallOf_mono g o (by linarith : 3 * r ≤ 1) hx) v
    simpa only [one_pow, mul_neg, mul_one] using! hh
  have hh := integral_cond_abs_sub_ball_average_le_gradient g hg hn o
    (by norm_num : (0 : ℝ) ≤ 1) hr (by linarith : 3 * r < 1) hRic' hf
  let Q := hyperbolicRadialVolume 1 (n - 1) (3 * r) /
    hyperbolicRadialVolume 1 (n - 1) r
  have hQ0 : 0 ≤ Q := (div_pos
    (hyperbolicRadialVolume_pos (by norm_num) (by positivity))
    (hyperbolicRadialVolume_pos (by norm_num) hr)).le
  have hQ : Q ≤ Real.exp m * 3 ^ n := by
    have hb := hyperbolicRadialVolume_ratio_le_power (n - 1)
      (by norm_num : (0 : ℝ) ≤ 1) hr (by linarith : r ≤ 3 * r)
    have hn' : n - 1 + 1 = n := by dsimp only [n]; omega
    rw [show 3 * r / r = (3 : ℝ) by field_simp, hn', one_mul] at hb
    apply hb.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith only [hr1, hm, mul_nonneg hm (show 0 ≤ 1 - 3 * r by linarith)]
  have he : Real.exp (m * (2 * r)) ≤ Real.exp m := by
    apply Real.exp_le_exp.mpr
    exact mul_le_of_le_one_right hm (by linarith)
  have hc : (4 * r * ((2 : ℝ) ^ (n - 1) * Real.exp (m * (2 * r)))) * Q ≤
      localRicciPoincareBound n * r := by
    have hs := mul_le_mul he hQ hQ0 (Real.exp_pos m).le
    have ht := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ 4 * r * (2 : ℝ) ^ (n - 1) by positivity)
    dsimp only [localRicciPoincareBound]
    nlinarith only [ht]
  have hgrad : 0 ≤ ∫ y, Real.sqrt (normGradSqFun g f y)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (3 * r)] :=
    integral_nonneg (fun _ => Real.sqrt_nonneg _)
  have hbound := mul_le_mul_of_nonneg_right hc hgrad
  simp only [one_mul] at hh
  exact hh.trans hbound
end DifferentialGeometry

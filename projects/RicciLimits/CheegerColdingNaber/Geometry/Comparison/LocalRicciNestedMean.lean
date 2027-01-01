/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.LocalRicciPoincareUniform

/-! Actual dyadic ball means controlled by dimension-uniform gradient averages. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry.Analysis
/-- A dimension-only coefficient for changing the radius of a ball mean by two. -/
def localRicciNestedMeanBound (n : ℕ) : ℝ :=
  (Real.exp ((n - 1 : ℕ) : ℝ) * 2 ^ n) * localRicciPoincareBound n

/-- The dimensional nested-mean coefficient is strictly positive. -/
theorem local_ricci_nested_mean_bound_pos (n : ℕ) :
    0 < localRicciNestedMeanBound n := by
  have hp := local_ricci_poincare_bound_pos n
  unfold localRicciNestedMeanBound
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

/-- The actual difference of concentric dyadic ball means is bounded by a
uniform dimensional constant times radius and the enlarged-ball gradient mean. -/
theorem abs_sub_dyadic_ball_average_le_uniform_gradient
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 6)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 1)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (riemannianBallOf g o 1)) :
    |(∫ x, f x ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (r / 2)]) -
      ∫ x, f x ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]| ≤
      localRicciNestedMeanBound (Module.finrank ℝ E) * r *
        ∫ y, Real.sqrt (normGradSqFun g f y)
          ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (3 * r)] := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let n := Module.finrank ℝ E
  let m : ℝ := ((n - 1 : ℕ) : ℝ)
  let D := Real.exp m * 2 ^ n
  have hD : 0 ≤ D := by positivity
  have hn' : n - 1 + 1 = n := by dsimp only [n]; omega
  have hRicr : ricciBoundedBelowOn g (riemannianBallOf g o r)
      (((n - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
    intro x hx v
    have hh := hRic x (riemannianBallOf_mono g o (by linarith : r ≤ 1) hx) v
    simpa only [one_pow, mul_neg, mul_one] using! hh
  have hratio : hyperbolicRadialVolume 1 (n - 1) r /
      hyperbolicRadialVolume 1 (n - 1) (r / 2) ≤ D := by
    have hh := hyperbolicRadialVolume_ratio_le_power (n - 1)
      (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 < r / 2) (by linarith : r / 2 ≤ r)
    rw [show r / (r / 2) = (2 : ℝ) by field_simp, hn', one_mul] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith)
  have hmass : μ (riemannianBallOf g o r) ≤ ENNReal.ofReal D * μ (riemannianBallOf g o (r / 2)) :=
    (riemannianBallOf_volume_le_hyperbolic_ratio g hg o (by norm_num : (0 : ℝ) ≤ 1)
      (by positivity : 0 < r / 2) (by linarith : r / 2 ≤ r) hRicr).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hratio) le_rfl)
  have hsmall := riemannianBall_volume_ne_zero_ne_top g hg o (by positivity : 0 < r / 2)
  have hbig := riemannianBall_volume_ne_zero_ne_top g hg o hr
  have hKU : riemannianClosedBallOf g o r ⊆ riemannianBallOf g o 1 := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by norm_num : (0 : ℝ) < 1)).mpr (by linarith))
  have hfi : IntegrableOn f (riemannianBallOf g o r) μ :=
    ((hf.continuousOn.mono hKU).integrableOn_compact (hg.closedEBall_isCompact o r)).mono_set
      (fun x hx => (show riemannianEDistOf g o x < ENNReal.ofReal r from hx).le)
  have hh := ProbabilityTheory.abs_integral_cond_sub_le_mean_oscillation
    (riemannianBallOf_mono g o (by linarith : r / 2 ≤ r))
    hsmall.1 hsmall.2 hbig.2 hD hmass hfi
  have hp := integral_cond_abs_sub_ball_average_le_uniform_gradient g hg hn o hr hr1 hRic hf
  have hbound := hh.trans (mul_le_mul_of_nonneg_left hp hD)
  simpa only [localRicciNestedMeanBound, ← mul_assoc] using hbound
end DifferentialGeometry

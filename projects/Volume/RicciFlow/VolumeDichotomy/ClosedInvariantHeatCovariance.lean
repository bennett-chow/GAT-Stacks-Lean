/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedHorizontalCompactOrbitTests
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # From compact directional estimates to exact transverse heat factorization -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Topology Manifold ContDiff BoundedContinuousFunction
namespace RicciFlow.VolumeDichotomy

/-- A compact-test covariance estimate whose sole error is the signed directional derivative
forces exact factorization for every bounded continuous orbit-invariant observable. The
probability, time-dependent Gaussian moment, and oscillatory multiplier are fixed throughout. -/
theorem closedLine_invariant_covariance_of_compact_directional_estimate
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    [SigmaCompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (w : M → ℝ) (sw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ w)
    (φ : ℝ → M → M) (sφ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry φ))
    (zero : ∀ x, φ 0 x = x) (add : ∀ s t x, φ s (φ t x) = φ (s + t) x)
    (traj : ∀ x, IsMIntegralCurve (fun t => φ t x) (gradientFun g w))
    (hw : ∀ t x, w (φ t x) = w x + t) (v : M →ᵇ ℝ) (A C : ℝ) (hC : 0 ≤ C)
    (compact : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f → HasCompactSupport f →
      |(∫ x, f x ∂μ)*A - ∫ x, f x*v x ∂μ| ≤
        C * ∫ x, |g.inner x (gradientFun g w x) (gradientFun g f x)| ∂μ)
    (a : M →ᵇ ℝ) (ha : ∀ t x, a (φ t x) = a x) :
    (∫ x, a x ∂μ)*A = ∫ x, a x*v x ∂μ := by
  obtain ⟨f,smooth,cap,approx,small⟩ := closedLine_compact_smooth_tests_for_invariant_observable
    g w sw φ sφ zero add traj hw a ha
  let B := ‖a‖+1
  have plain := tendsto_integral_of_dominated_convergence (μ := μ) (F := f) (f := fun x => a x)
    (fun _ => B) (fun n => (smooth n).1.continuous.aestronglyMeasurable) (integrable_const B)
    (fun n => .of_forall fun x => cap n x) (.of_forall approx)
  have mixed := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => f n x*v x) (f := fun x => a x*v x) (fun _ => B*‖v‖)
    (fun n => ((smooth n).1.continuous.mul v.continuous).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun x => (norm_mul _ _).le.trans
      (mul_le_mul (cap n x) (v.norm_coe_le_norm x) (norm_nonneg _) (by dsimp [B]; positivity)))
    (.of_forall fun x => (approx x).mul_const (v x))
  have lim := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul B).const_mul C
  simp only [mul_zero] at lim
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_tendsto_of_tendsto (((plain.mul_const A).sub mixed).abs) lim
  refine .of_forall fun n => (compact _ (smooth n).1 (smooth n).2).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC
  rw [mul_one_div]
  let D (x : M) := |g.inner x (gradientFun g w x) (gradientFun g (f n) x)|
  have meas : AEStronglyMeasurable D μ :=
    (contMDiff_g_inner_of_smooth_sections g ⟨_,gradientFun_smooth g sw⟩
      ⟨_,gradientFun_smooth g (smooth n).1⟩).continuous.abs.aestronglyMeasurable
  have dint : Integrable D μ := Integrable.of_bound meas (B/(n+1))
    (.of_forall fun x => by simpa only [D,Real.norm_eq_abs,abs_abs] using small n x)
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono dint (integrable_const (B/(n+1))) (small n)

end RicciFlow.VolumeDichotomy

/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/

import CheegerColdingNaber.Geometry.Comparison.LocalPoincare
import CheegerColdingNaber.Geometry.Metric.GradientGramEnergy
import CheegerColdingNaber.MeasureTheory.NestedMean

/-! Actual gradient-Gram oscillation and smaller-ball absolute-error transfer.
Source: CN15 published Section 3.2, Claim 2, (3.57), printed p.1120. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
open Tensor0SBundle Geometry.Connection
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Scaled Hessian energy controls normalized oscillation of an actual gradient
Gram entry. The constant is independent of absolute ball volume. -/
theorem integral_cond_abs_gradient_pairing_sub_mean_le_of_scaled_hessian_energy
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r ρ L ε : ℝ}
    (hq : 0 ≤ q) (hr : 0 < r) (hρ : 3 * r < ρ) (hε : 0 ≤ ε)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (3 * r))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f h : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o ρ))
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h (riemannianBallOf g o ρ))
    (hLf : ∀ x ∈ riemannianBallOf g o (3 * r),
      Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ L)
    (hLh : ∀ x ∈ riemannianBallOf g o (3 * r),
      Real.sqrt (g.inner x (gradFun g h x) (gradFun g h x)) ≤ L)
    (hEf : r ^ 2 * (∫ x, normSq0S g x 2 (hessTensorAt g f x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (3 * r)]) ≤ ε ^ 2)
    (hEh : r ^ 2 * (∫ x, normSq0S g x 2 (hessTensorAt g h x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (3 * r)]) ≤ ε ^ 2) :
    let φ := fun x => g.inner x (gradFun g f x) (gradFun g h x)
    (∫ x, |φ x - ∫ y, φ y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]|
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]) ≤
      8 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))) *
        (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (3 * r) /
          hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r) * L * ε := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hopen (s : ℝ) : IsOpen (riemannianBallOf g o s) :=
    isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g o) continuous_const
  have hS0 : μ (riemannianBallOf g o (3 * r)) ≠ 0 := by
    apply (hopen (3 * r)).measure_ne_zero μ
    refine ⟨o, ?_⟩
    change riemannianEDistOf g o o < ENNReal.ofReal (3 * r)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hKU : riemannianClosedBallOf g o (3 * r) ⊆ riemannianBallOf g o ρ := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < ρ) |>.mpr hρ)
  have hSK : riemannianBallOf g o (3 * r) ⊆ riemannianClosedBallOf g o (3 * r) := by
    intro x hx
    change riemannianEDistOf g o x < ENNReal.ofReal (3 * r) at hx
    exact hx.le
  have hEf' : (∫ x, normSq0S g x 2 (hessTensorAt g f x)
      ∂μ[|riemannianBallOf g o (3 * r)]) ≤ (ε / r) ^ 2 := by
    rw [div_pow]
    exact (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by nlinarith [hEf])
  have hEh' : (∫ x, normSq0S g x 2 (hessTensorAt g h x)
      ∂μ[|riemannianBallOf g o (3 * r)]) ≤ (ε / r) ^ 2 := by
    rw [div_pow]
    exact (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by nlinarith [hEh])
  have hgrad := integral_cond_gradient_pairing_le_of_hessian_energy g
    (hopen ρ) (hg.closedEBall_isCompact o (3 * r)) hKU hSK (hopen (3 * r)).measurableSet
    hS0 hf hh (div_nonneg hε hr.le) hLf hLh hEf' hEh'
  let φ := fun x => g.inner x (gradFun g f x) (gradFun g h x)
  have hφ : ContMDiffOn I 𝓘(ℝ, ℝ) 1 φ (riemannianBallOf g o ρ) :=
    (contMDiffOn_inner_gradFun g (hopen ρ) hf hh).of_le (by simp)
  have hp := integral_cond_abs_sub_ball_average_le_gradient g hg hn o hq hr hρ hRic hφ
  let C := (2 : ℝ) ^ (Module.finrank ℝ E - 1) *
    Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))
  let D := hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (3 * r) /
    hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r
  have hD : 0 ≤ D := div_nonneg
    (hyperbolicRadialVolume_pos hq (by linarith : 0 < 3 * r)).le
    (hyperbolicRadialVolume_pos hq hr).le
  calc
    _ ≤ (4 * r * C * D) * ∫ x,
        Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x))
          ∂μ[|riemannianBallOf g o (3 * r)] := hp
    _ ≤ (4 * r * C * D) * (2 * L * (ε / r)) :=
      mul_le_mul_of_nonneg_left hgrad (by dsimp only [C]; positivity)
    _ = _ := by
      change 4 * r * C * D * (2 * L * (ε / r)) = 8 * C * D * L * ε
      field_simp
      ring

/-- The actual smaller-ball absolute Gram error propagates to a larger ball
with quantitative control by scaled Hessian energy and local Ricci bounds. -/
theorem integral_cond_abs_gradient_pairing_sub_le_small_ball_error
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q s r ρ L ε c : ℝ}
    (hq : 0 ≤ q) (hs : 0 < s) (hsr : s ≤ r) (hρ : 3 * r < ρ) (hε : 0 ≤ ε)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (3 * r))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f h : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o ρ))
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h (riemannianBallOf g o ρ))
    (hLf : ∀ x ∈ riemannianBallOf g o (3 * r),
      Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) ≤ L)
    (hLh : ∀ x ∈ riemannianBallOf g o (3 * r),
      Real.sqrt (g.inner x (gradFun g h x) (gradFun g h x)) ≤ L)
    (hEf : r ^ 2 * (∫ x, normSq0S g x 2 (hessTensorAt g f x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (3 * r)]) ≤ ε ^ 2)
    (hEh : r ^ 2 * (∫ x, normSq0S g x 2 (hessTensorAt g h x)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (3 * r)]) ≤ ε ^ 2)
    :
    (∫ x, |g.inner x (gradFun g f x) (gradFun g h x) - c|
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]) ≤
      (∫ x, |g.inner x (gradFun g f x) (gradFun g h x) - c|
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o s]) +
      (1 + hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r /
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) s) *
      (8 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))) *
        (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (3 * r) /
          hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r) * L * ε) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hr : 0 < r := hs.trans_le hsr
  have hopen (t : ℝ) : IsOpen (riemannianBallOf g o t) :=
    isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g o) continuous_const
  have hA0 : μ (riemannianBallOf g o s) ≠ 0 := by
    apply (hopen s).measure_ne_zero μ
    refine ⟨o, ?_⟩
    change riemannianEDistOf g o o < ENNReal.ofReal s
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hs
  have hAK (t : ℝ) : riemannianBallOf g o t ⊆ riemannianClosedBallOf g o t := by
    intro x hx
    change riemannianEDistOf g o x < ENNReal.ofReal t at hx
    exact hx.le
  have hfin (t : ℝ) : μ (riemannianBallOf g o t) ≠ ⊤ :=
    ne_of_lt ((measure_mono (hAK t)).trans_lt (hg.closedEBall_isCompact o t).measure_lt_top)
  have hKU : riemannianClosedBallOf g o r ⊆ riemannianBallOf g o ρ := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < ρ) |>.mpr
      (by linarith : r < ρ))
  let φ := fun x => g.inner x (gradFun g f x) (gradFun g h x)
  have hφ := contMDiffOn_inner_gradFun g (hopen ρ) hf hh
  have hi : IntegrableOn φ (riemannianBallOf g o r) μ :=
    ((hφ.continuousOn.mono hKU).integrableOn_compact
      (hg.closedEBall_isCompact o r)).mono_set (hAK r)
  let D := hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r /
    hyperbolicRadialVolume q (Module.finrank ℝ E - 1) s
  have hD : 0 ≤ D := div_nonneg (hyperbolicRadialVolume_pos hq hr).le
    (hyperbolicRadialVolume_pos hq hs).le
  have hmass := riemannianBallOf_volume_le_hyperbolic_ratio g hg o hq hs hsr
    (fun x hx => hRic x (riemannianBallOf_mono g o (by linarith : r ≤ 3 * r) hx))
  have ha := ProbabilityTheory.integral_cond_abs_sub_le_small_set_error
    (riemannianBallOf_mono g o hsr) hA0 (hfin s) (hfin r) hD hmass hi c
  have ho := integral_cond_abs_gradient_pairing_sub_mean_le_of_scaled_hessian_energy g hg hn o
    hq hr hρ hε hRic hf hh hLf hLh hEf hEh
  exact ha.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ho (by linarith : 0 ≤ 1 + D)))
end DifferentialGeometry

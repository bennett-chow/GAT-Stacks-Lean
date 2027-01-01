/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.LipschitzApproximation

/-! A common-buffer energy bound gives a uniform vanishing approximation rate. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Metric Filter
open scoped Manifold ContDiff ENNReal NNReal ProbabilityTheory Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure BonnetMyers
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem model_volume_mono (d : ℕ) {q s t : ℝ} (hq : 0 ≤ q)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    hyperbolicRadialVolume q d s ≤ hyperbolicRadialVolume q d t := by
  apply intervalIntegral.integral_mono_interval le_rfl hs hst _
    ((hyperbolicDen_continuous q d).intervalIntegrable _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact pow_nonneg (hx.1.le.trans (hyperbolicSn_ge_self hq hx.1.le)) d

/-- A single normalized energy bound on a common buffer gives an explicit
scale-independent coefficient multiplying the square of the approximation scale. -/
theorem exists_lipschitz_ambient_riemannianBall_approximation_of_energy_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {q R r r₀ ρ B Λ : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hr : 0 < r) (hrr₀ : r ≤ r₀) (hρ : R + 6 * r₀ < ρ)
    (hRic : RicciBoundedBelow g
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) (o : M)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (riemannianBallOf g o ρ))
    (hB : 0 ≤ B) (hfB : ∀ x ∈ riemannianBallOf g o ρ, |f x| ≤ B)
    (henergy : (∫⁻ y, ENNReal.ofReal (g.inner y (Geometry.Operator.gradFun g f y)
      (Geometry.Operator.gradFun g f y))
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (R + 6 * r₀)]) ≤
        ENNReal.ofReal Λ)
    {Z : Type*} [PseudoMetricSpace Z] (e : riemannianClosedBallOf g o R → Z)
    (he : ∀ x y, edist (e x) (e y) = riemannianEDistOf g (x : M) (y : M)) :
    let d := Module.finrank ℝ E - 1
    let N := (Real.exp (q * (d : ℝ) * (7 * r₀)) * (42 : ℝ) ^ Module.finrank ℝ E) ^ 2
    let D := hyperbolicRadialVolume q d (R + 6 * r₀) / hyperbolicRadialVolume q d R
    ∃ F : Z → ℝ,
      LipschitzWith (Real.toNNReal (2 *
        (hyperbolicRadialVolume q d (R + r) / hyperbolicRadialVolume q d (r / 3)) ^ 2 * B / r)) F ∧
      (∀ z, |F z| ≤ B) ∧
      (∫⁻ x : riemannianClosedBallOf g o R, ‖f x - F (e x)‖ₑ ^ 2
        ∂(riemannianBallProbability g hg o R hR : Measure (riemannianClosedBallOf g o R))) ≤
      ENNReal.ofReal ((32 * (2 : ℝ) ^ d * Real.exp (q * (d : ℝ) * (4 * r₀)) *
        N * D ^ 2 * Λ) * r ^ 2) := by
  let d := Module.finrank ℝ E - 1
  let T := R + 6 * r₀
  let D := hyperbolicRadialVolume q d T / hyperbolicRadialVolume q d R
  have hr₀ : 0 < r₀ := hr.trans_le hrr₀
  have hT : 0 < T := by dsimp [T]; positivity
  have hD : 0 ≤ D := (div_pos (hyperbolicRadialVolume_pos hq hT)
    (hyperbolicRadialVolume_pos hq hR)).le
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hAK (t : ℝ) : riemannianBallOf g o t ⊆ riemannianClosedBallOf g o t := by
    intro x hx
    exact (show riemannianEDistOf g o x < ENNReal.ofReal t from hx).le
  have hpos {t : ℝ} (ht : 0 < t) : μ (riemannianBallOf g o t) ≠ 0 := by
    apply (isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g o)
      continuous_const).measure_ne_zero μ
    refine ⟨o, ?_⟩
    change riemannianEDistOf g o o < ENNReal.ofReal t
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr ht
  have hfin (t : ℝ) : μ (riemannianBallOf g o t) ≠ ⊤ :=
    ((measure_mono (hAK t)).trans_lt (hg.closedEBall_isCompact o t).measure_lt_top).ne
  have hmass0 := riemannianBallOf_volume_le_hyperbolic_ratio g hg o hq hR
    (by dsimp [T]; linarith : R ≤ T) (ricciBoundedBelowOn_of_global hRic)
  have hmass : μ (riemannianBallOf g o T) ≤ ENNReal.ofReal D *
      μ (riemannianBallOf g o (R + 6 * r)) := hmass0.trans
    (mul_le_mul' le_rfl (measure_mono (riemannianBallOf_mono g o (by linarith))))
  have hgrad := ProbabilityTheory.lintegral_cond_le_of_mass_le
    (μ := μ) (riemannianBallOf_mono g o (by dsimp [T]; linarith : R + 6 * r ≤ T))
    (hpos (by positivity : 0 < R + 6 * r)) (hfin (R + 6 * r)) (hfin T) hmass
    (fun y => ENNReal.ofReal (g.inner y (Geometry.Operator.gradFun g f y)
      (Geometry.Operator.gradFun g f y))) henergy
  obtain ⟨F, hF, hFB, herr⟩ := exists_lipschitz_ambient_riemannianBall_L2_approximation
    g hg hn hq hR hr hrr₀ (by linarith) hRic o hf hB hfB e he
  have hratio : hyperbolicRadialVolume q d (R + 6 * r) / hyperbolicRadialVolume q d R ≤ D := by
    apply div_le_div_of_nonneg_right _ (hyperbolicRadialVolume_pos hq hR).le
    exact model_volume_mono d hq (by positivity) (by dsimp [T]; linarith)
  have hcoef : 8 * (2 * r) ^ 2 * ((2 : ℝ) ^ d * Real.exp (q * (d : ℝ) * (4 * r))) ≤
      (32 * (2 : ℝ) ^ d * Real.exp (q * (d : ℝ) * (4 * r₀))) * r ^ 2 := by
    have hexp : Real.exp (q * (d : ℝ) * (4 * r)) ≤ Real.exp (q * (d : ℝ) * (4 * r₀)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 32 * (2 : ℝ) ^ d * r ^ 2)]
  refine ⟨F, hF, hFB, herr.trans ?_⟩
  apply (mul_le_mul' (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) le_rfl)
    (ENNReal.ofReal_le_ofReal hratio)) hgrad).trans_eq
  rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ Real.exp (q * (d : ℝ) * (7 * r₀)) *
    (42 : ℝ) ^ Module.finrank ℝ E)]
  rw [← ENNReal.ofReal_mul hD]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 32 * (2 : ℝ) ^ d *
    Real.exp (q * (d : ℝ) * (4 * r₀)) * r ^ 2)]
  rw [← ENNReal.ofReal_mul (by positivity)]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp [D, d, T]
  ring
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

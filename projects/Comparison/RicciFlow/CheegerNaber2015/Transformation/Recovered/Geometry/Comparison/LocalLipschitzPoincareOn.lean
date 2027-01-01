/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Comparison.LocalLipschitzPoincare
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.IntrinsicLocalLipschitzExtension

/-! Conditional Poincare for original functions Lipschitz only on the triple ball. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Original local Lipschitz data satisfy normalized nonnegative Poincare with
their actual mean and gradient. The proof constructs a global extension and
checks genuine square-integrability before converting the real inequality. -/
theorem lintegral_cond_enorm_sub_ball_average_sq_le_gradient_sq_lipschitzOn
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (3 * r))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x ∈ riemannianBallOf g o (3 * r), ∀ y ∈ riemannianBallOf g o (3 * r),
      edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y) :
    (∫⁻ x, ‖f x - ∫ y, f y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]‖ₑ ^ 2
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]) ≤
      ENNReal.ofReal (8 * r ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))) *
        (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (3 * r) /
          hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r)) *
      ∫⁻ y, ENNReal.ofReal (normGradSqFun g f y)
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (3 * r)] := by
  let μ := riemannianVolumeMeasure I M g
  let ν (s : ℝ) := μ[|riemannianBallOf g o s]
  have hopen (s : ℝ) : IsOpen (riemannianBallOf g o s) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hsub : riemannianBallOf g o r ⊆ riemannianBallOf g o (3 * r) :=
    riemannianBallOf_mono g o (by linarith)
  obtain ⟨F, hF, heq, hgrad⟩ :=
    exists_intrinsic_lipschitz_extension_eq_grad_on g (hopen (3 * r)) hf
  have hfe : f =ᵐ[ν r] F :=
    ProbabilityTheory.ae_cond_of_forall_mem (hopen r).measurableSet fun _ hx => heq (hsub hx)
  have hge : normGradSqFun g f =ᵐ[ν (3 * r)] normGradSqFun g F := by
    apply ProbabilityTheory.ae_cond_of_forall_mem (hopen (3 * r)).measurableSet
    intro x hx
    simp only [normGradSqFun_def, hgrad x hx]
  have hmean : (∫ y, f y ∂ν r) = ∫ y, F y ∂ν r := integral_congr_ae hfe
  have hleft : (∫⁻ x, ‖f x - ∫ y, f y ∂ν r‖ₑ ^ 2 ∂ν r) =
      ∫⁻ x, ‖F x - ∫ y, F y ∂ν r‖ₑ ^ 2 ∂ν r := by
    rw [hmean]
    exact lintegral_congr_ae (hfe.mono fun _ hx => congrArg (fun t => ‖t - ∫ y, F y ∂ν r‖ₑ ^ 2) hx)
  have hright : (∫⁻ y, ENNReal.ofReal (normGradSqFun g f y) ∂ν (3 * r)) =
      ∫⁻ y, ENNReal.ofReal (normGradSqFun g F y) ∂ν (3 * r) :=
    lintegral_congr_ae (hge.mono fun _ hx => congrArg ENNReal.ofReal hx)
  change (∫⁻ x, ‖f x - ∫ y, f y ∂ν r‖ₑ ^ 2 ∂ν r) ≤ _
  rw [hleft, hright]
  let : IsProbabilityMeasure (ν r) := isProbabilityMeasure_cond_riemannianBall g hg o hr
  have hFc := Analysis.Sobolev.IntrinsicLp.intrinsic_lip_cont g hF
  have hFm : MemLp F 2 (ν r) := by
    obtain ⟨B, hB⟩ := (hg.closedEBall_isCompact o r).exists_bound_of_continuousOn hFc.continuousOn
    apply MemLp.of_bound hFc.aestronglyMeasurable B
    apply ProbabilityTheory.ae_cond_of_forall_mem (hopen r).measurableSet
    exact fun x hx => hB x (show riemannianEDistOf g o x ≤ ENNReal.ofReal r from hx.le)
  have hvar : Integrable (fun x => (F x - ∫ y, F y ∂ν r) ^ 2) (ν r) :=
    (hFm.sub (memLp_const _)).integrable_sq
  have hEi : Integrable (normGradSqFun g F) (ν (3 * r)) := by
    have hi := integrableOn_normGradSq_lipschitz_of_measure_ne_top g hF
      (riemannianBall_volume_ne_zero_ne_top g hg o (show 0 < 3 * r by positivity)).2
    simpa only [ν, ProbabilityTheory.cond, Measure.restrict_apply_univ] using hi.to_average
  have hp := ENNReal.ofReal_le_ofReal
    (integral_cond_sub_ball_average_sq_le_gradient_sq_lipschitz g hg hn o hq hr hRic hF)
  have hC : 0 ≤ 8 * r ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
      Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))) *
      (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (3 * r) /
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r) := by
    have hnumer := (hyperbolicRadialVolume_pos (d := Module.finrank ℝ E - 1) hq
      (show 0 < 3 * r by positivity)).le
    have hdenom := (hyperbolicRadialVolume_pos (d := Module.finrank ℝ E - 1) hq hr).le
    positivity
  rw [ofReal_integral_eq_lintegral_ofReal hvar (Eventually.of_forall fun _ => sq_nonneg _),
    ENNReal.ofReal_mul hC,
    ofReal_integral_eq_lintegral_ofReal
      (show Integrable (fun y => g.inner y (gradFun g F y) (gradFun g F y))
        (ν (3 * r)) from hEi)
      (Eventually.of_forall (fun y => metric_inner_self_nonneg g y (gradFun g F y)))] at hp
  convert hp using 1
  · apply lintegral_congr
    intro x
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  · simp only [normGradSqFun_def]

end DifferentialGeometry

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CompactEntropy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.ClosedFlow
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Scaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.DensityInverse
import DifferentialGeometry.Geometry.Operator.NormGradSqScaling
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling

/-! # Scale-invariant W bounds on the finite-time source of the blow-ups -/

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open MeasureTheory Set
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section
namespace BryantBlueprint

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The entire weighted measure, including its normalization, is invariant when the
metric and the heat time scale by the same positive factor and the potential is fixed. -/
theorem perelmanWeightedMeasure_scaleMetric (g : SmoothRiemannianMetric I M)
    {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (f : M → ℝ) :
    perelmanWeightedMeasure (riemannianVolumeMeasure I M (scaleMetric c hc g))
      (Module.finrank ℝ E) (c * τ) f =
    perelmanWeightedMeasure (riemannianVolumeMeasure I M g) (Module.finrank ℝ E) τ f := by
  ext s hs
  simpa only [perelmanWeightedMeasure, withDensity_apply _ hs] using
    setLIntegral_perelmanDensity_scaleMetric g hc hτ f s

/-- Perelman's W functional is unchanged under parabolic rescaling. -/
theorem wFunctional_scaleMetric (g : SmoothRiemannianMetric I M)
    {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (f : M → ℝ) :
    wFunctional (riemannianVolumeMeasure I M (scaleMetric c hc g)) (Module.finrank ℝ E)
      (c * τ) (metricScalarAt (scaleMetric c hc g)) (normGradSqFun (scaleMetric c hc g) f) f =
    wFunctional (riemannianVolumeMeasure I M g) (Module.finrank ℝ E) τ
      (metricScalarAt g) (normGradSqFun g f) f := by
  unfold wFunctional
  rw [perelmanWeightedMeasure_scaleMetric g hc hτ]
  apply integral_congr_ae
  filter_upwards with x
  simp only [wEntropyBracket, metricScalarAt_scaleMetric, normGradSqFun_scaleMetric]
  field_simp

/-- Uniform W lower bound expressed in the actual parabolically rescaled metric of
any slice of any blow-up of one closed four-dimensional Ricci flow. The original heat
scale is `τ`; both its rescaled time and the metric tensor scale by `c`. -/
theorem rescaledW_lower_four_closedOpen [CompactSpace M] [NeZero (Module.finrank ℝ E)]
    [I.Boundaryless] [BoundarylessManifold I M] {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (hS : IsSolutionOn S) (hdim : Module.finrank ℝ E = 4) (τmax : ℝ) :
    ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ τ ∈ Ioc 0 τmax, ∀ (c : ℝ) (hc : 0 < c)
      (f : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ f →
      let g := scaleMetric c hc (S.family.metric t)
      perelmanWeightedMeasure (riemannianVolumeMeasure I M g) 4 (c * τ) f univ = 1 →
      B ≤ wFunctional (riemannianVolumeMeasure I M g) 4 (c * τ)
        (metricScalarAt g) (normGradSqFun g f) f := by
  obtain ⟨B, hB⟩ := flowW_uniform_lower_four_closedOpen hT S hS hdim τmax
  refine ⟨B, ?_⟩
  intro t ht τ hτ c hc f hf
  dsimp only
  intro hm
  let g := S.family.metric t
  let μ := riemannianVolumeMeasure I M g
  let u := perelmanDensity (Module.finrank ℝ E) τ f
  have hp (x : M) : 0 < u x := mul_pos (prefactor_pos _ hτ.1) (Real.exp_pos _)
  have hu : ContMDiff I 𝓘(ℝ) ∞ u := contMDiff_const.mul (Real.contDiff_exp.contMDiff.comp hf.neg)
  have hunit : ∫ x, u x ∂μ = 1 := by
    rw [← hdim, perelmanWeightedMeasure_scaleMetric g hc hτ.1 f] at hm
    simp only [perelmanWeightedMeasure, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hm
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => (hp x).le)
      hu.continuous.aestronglyMeasurable]
    simpa only [u, μ, ENNReal.toReal_one] using congrArg ENNReal.toReal hm
  have hsc : S.scalar t = metricScalarAt g := by
    funext x
    rw [SolutionOn.scalar_eq_metricTrace]
    rfl
  change B ≤ wFunctional (riemannianVolumeMeasure I M (scaleMetric c hc g)) 4 (c * τ) _ _ f
  rw [← hdim, wFunctional_scaleMetric g hc hτ.1 f]
  have h := hB t ht τ hτ hu hp hunit
  unfold flowW at h
  have hgrad : (fun x => g.inner x (gradientFun g f x) (gradientFun g f x)) =
      normGradSqFun g f := by
    funext x
    rw [gradient_eq_gradFun]
    rfl
  simpa only [u, hsc, potential_density _ hτ.1, ← hgrad, g] using h

attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact

local notation "I₄" => 𝓘(ℝ, Euc 4)
private local instance : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩

/-- All the rescalings in the definition of a singularity model share the same
W entropy floor. Here `r` is an actual time in the rescaled pointed past at `t`
and `θ` is expressed entirely in the rescaled unit of time. -/
theorem ClosedFlowSource.rescaledW_lower (S : ClosedFlowSource) :
    ∃ B : ℝ, ∀ (t : Ico 0 S.endTime) (l : ℝ≥0) (hl : 0 < (l : ℝ))
      (r : Bamler.MetricFlow.parabolicTimes (Ico 0 S.endTime ∩ Iic (t : ℝ)) l
        (-((l : ℝ) ^ 2 * t))) (θ : ℝ), θ ∈ Ioc 0 ((l : ℝ) ^ 2 * S.endTime) →
      ∀ (f : S.Space → ℝ), ContMDiff I₄ 𝓘(ℝ) ∞ f →
        let g := scaleMetric ((l : ℝ) ^ 2) (sq_pos_of_pos hl)
          (S.solution.family.metric (t + (r : ℝ) / (l : ℝ) ^ 2))
        perelmanWeightedMeasure (riemannianVolumeMeasure I₄ S.Space g) 4 θ f univ = 1 →
        B ≤ wFunctional (riemannianVolumeMeasure I₄ S.Space g) 4 θ
          (metricScalarAt g) (normGradSqFun g f) f := by
  obtain ⟨B, hB⟩ := rescaledW_lower_four_closedOpen S.positiveTime S.solution S.solves
    (by simp) S.endTime
  refine ⟨B, ?_⟩
  intro t l hl r θ hθ f hf
  let : NeZero l := ⟨fun he => by simp [he] at hl⟩
  have hs := sq_pos_of_pos hl
  have hr := (Bamler.MetricFlow.mem_shiftTimes.mp r.property).1
  have hτ : θ / (l : ℝ) ^ 2 ∈ Ioc 0 S.endTime :=
    ⟨div_pos hθ.1 hs, (div_le_iff₀ hs).mpr (by simpa only [mul_comm S.endTime] using hθ.2)⟩
  simpa only [mul_div_cancel₀ θ hs.ne'] using
    hB _ hr _ hτ _ hs f hf

end BryantBlueprint

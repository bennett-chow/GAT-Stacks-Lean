/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.KernelPoincare
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-!
# The normalized Fisher bound and its zero directions

The upper bound is obtained by applying reverse Poincaré to the frozen source
score and using metric Cauchy--Schwarz. It is one ingredient for the short-time
limit, not a proof of that limit or of injectivity of the score.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator RicciFlow.Bamler.Score
open scoped Manifold ContDiff

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)

omit [I.Boundaryless] in
/-- A zero direction of the normalized Fisher tensor has identically zero score.
This isolates exactly the remaining injectivity issue. -/
theorem kernelFisherForm_eq_zero_iff_score (x : M) (v : TangentSpace I x) :
    kernelFisherForm hK has hst htb x v v = 0 ↔ ∀ y, kernelScore K t s x v y = 0 := by
  let ν := conjugateKernelMeasure g K t x s
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has hst.le htb x
  let : (sliceVolume g s).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (g s)
  have hν : sliceVolume g s ≪ ν := by
    dsimp only [ν]
    rw [conjugateKernelMeasure_of_lt g K hst]
    apply withDensity_absolutelyContinuous'
    · exact (ENNReal.measurable_ofReal.comp
        ((hK.smooth.contMDiff_spatial has hst htb).continuous.comp
          (continuous_const.prodMk continuous_id)).measurable).aemeasurable
    · exact Filter.Eventually.of_forall (fun y =>
        (ENNReal.ofReal_pos.mpr (hK.positive s t has hst htb x y)).ne')
  let : ν.IsOpenPosMeasure := hν.isOpenPosMeasure
  have hq := (kernelScore_contMDiff hK has hst htb x v).continuous
  rw [kernelFisherForm_apply]
  have ht : 2 * (t-s) ≠ 0 := mul_ne_zero (by norm_num) (sub_pos.mpr hst).ne'
  rw [mul_eq_zero, or_iff_right ht]
  constructor
  · intro he
    have hi : Integrable (fun y => kernelScore K t s x v y * kernelScore K t s x v y) ν :=
      (hq.mul hq).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hae := (integral_eq_zero_iff_of_nonneg
      (fun y => mul_self_nonneg (kernelScore K t s x v y)) hi).mp he
    have hall := Measure.eq_of_ae_eq hae (hq.mul hq) continuous_zero
    intro y
    exact mul_self_eq_zero.mp (congrFun hall y)
  · intro he
    simp only [he, mul_zero, integral_zero]

/-- Under super-Ricci flow, the normalized Fisher tensor is bounded above by
the source metric at the later time. -/
theorem kernelFisherForm_le_metric (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)
    (x : M) (v : TangentSpace I x) :
    kernelFisherForm hK has hst htb x v v ≤ (g t).inner x v v := by
  let q := kernelScore K t s x v
  let F := ∫ y, (q y)^2 ∂conjugateKernelMeasure g K t x s
  let u := kernelEvolution g K s q t
  have hf := kernelEvolution_frozen_score hK has hst htb x v
  change u x = 0 ∧ ProbabilityTheory.variance q (conjugateKernelMeasure g K t x s) = F ∧
    (g t).inner x v (gradientFun (g t) u x) = F ∧
    kernelFisherForm hK has hst htb x v v = 2 * (t-s) * F at hf
  have hp := kernelEvolution_reverse_poincare hK hg has hst htb q
    (kernelScore_contMDiff hK has hst htb x v).continuous hSR x
  rw [hf.2.1] at hp
  have hc := (g t).metric_inner_cauchy_schwarz_sq x v (gradientFun (g t) u x)
  rw [hf.2.2.1] at hc
  have hF : 0 ≤ F := integral_nonneg (fun y => sq_nonneg (q y))
  have hv : 0 ≤ (g t).inner x v v := metric_inner_self_nonneg (g t) x v
  rw [hf.2.2.2]
  rcases eq_or_lt_of_le hF with hzero | hpos
  · rw [← hzero, mul_zero]
    exact hv
  · have hmul := mul_le_mul_of_nonneg_left hp hv
    have hc' := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 * (t-s) by positivity)
    apply (mul_le_mul_iff_left₀ hpos).mp
    nlinarith

end RicciFlow.HeatTensors

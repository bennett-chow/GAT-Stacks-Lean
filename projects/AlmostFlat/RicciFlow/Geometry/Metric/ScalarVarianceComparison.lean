/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.VarianceComparison
import RicciFlow.Geometry.Operator.Gradient.MetricComparison
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison

/-! # Scalar Poincare transport between comparable metrics

The volume and dual-gradient comparisons refer to the actual supplied metrics.
Variance minimization permits their averages to differ. Quadratic comparison
by Q loses the factor Q^(n+1), with no curvature control on the second metric.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry
open Integral.Measure Operator Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Transport an actual scalar variance estimate with the explicit factor
`Q^(n+1)`. The mean on each side uses that metric's own Riemannian volume. -/
theorem integral_norm_sub_average_sq_le_of_metric_comparison
    (g h : SmoothRiemannianMetric I M) {Q C : ℝ} (hQ : 0 < Q) (hC : 0 ≤ C)
    (hlower : ∀ x : M, ∀ v : TangentSpace I x, g.inner x v v ≤ Q * h.inner x v v)
    (hupper : ∀ x : M, ∀ v : TangentSpace I x, h.inner x v v ≤ Q * g.inner x v v)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hgap : let μ := riemannianVolumeMeasure I M g
      (∫ x, ‖f x - ⨍ y, f y ∂μ‖ ^ 2 ∂μ) ≤ C * ∫ x, normGradSqFun g f x ∂μ) :
    let ν := riemannianVolumeMeasure I M h
    (∫ x, ‖f x - ⨍ y, f y ∂ν‖ ^ 2 ∂ν) ≤
      (C * Q ^ (Module.finrank ℝ E + 1)) * ∫ x, normGradSqFun h f x ∂ν := by
  let μ := riemannianVolumeMeasure I M g
  let ν := riemannianVolumeMeasure I M h
  let J := Real.sqrt (Q ^ Module.finrank ℝ E)
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : IsFiniteMeasure ν := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace h
  have hμν : μ ≤ ENNReal.ofReal J • ν := volumeMeasure_le h g hQ hlower
  have hνμ : ν ≤ ENNReal.ofReal J • μ := volumeMeasure_le g h hQ hupper
  have hfm : MemLp f 2 μ := by
    obtain ⟨B, hB⟩ := (isCompact_univ.image hf.continuous).isBounded.exists_norm_le
    exact MemLp.of_bound hf.continuous.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x => hB _ (mem_image_of_mem f (mem_univ x)))
  have hvar := integral_norm_sub_average_sq_le_of_measure_le hfm hJ hνμ
  have hg : Integrable (normGradSqFun g f) μ :=
    (normGradSqFun_continuous g hf).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hhμ : Integrable (normGradSqFun h f) μ :=
    (normGradSqFun_continuous h hf).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hhν : Integrable (normGradSqFun h f) ν :=
    (normGradSqFun_continuous h hf).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have he : (∫ x, normGradSqFun g f x ∂μ) ≤ Q * (∫ x, normGradSqFun h f x ∂μ) := by
    rw [← integral_const_mul]
    exact integral_mono hg (hhμ.const_mul Q)
      (fun x => normGradSqFun_le_mul_of_metric_le g h f x hQ.le (hupper x))
  have hv := integral_mono_measure hμν
    (Filter.Eventually.of_forall (normGradSqFun_nonneg h f))
    (hhν.smul_measure (c := ENNReal.ofReal J) ENNReal.ofReal_ne_top)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hJ, smul_eq_mul] at hv
  calc
    _ ≤ J * ∫ x, ‖f x - ⨍ y, f y ∂μ‖ ^ 2 ∂μ := hvar
    _ ≤ J * (C * ∫ x, normGradSqFun g f x ∂μ) := mul_le_mul_of_nonneg_left hgap hJ
    _ ≤ J * (C * (Q * ∫ x, normGradSqFun h f x ∂μ)) := by gcongr
    _ ≤ J * (C * (Q * (J * ∫ x, normGradSqFun h f x ∂ν))) := by gcongr
    _ = _ := by
      have hjj : J * J = Q ^ Module.finrank ℝ E := Real.mul_self_sqrt (pow_nonneg hQ.le _)
      rw [show J * (C * (Q * (J * ∫ x, normGradSqFun h f x ∂ν))) =
        C * (J * J * Q) * ∫ x, normGradSqFun h f x ∂ν by ring, hjj, ← pow_succ]

end DifferentialGeometry.Geometry

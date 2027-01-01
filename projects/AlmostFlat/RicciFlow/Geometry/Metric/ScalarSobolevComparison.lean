/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.NormalizationComparison
import RicciFlow.Geometry.Operator.Gradient.MetricComparison
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison

/-! # Normalized scalar Sobolev stability under metric comparison

Both measures are normalized by their own total volume. The actual dual
gradient comparison and the actual volume comparison suffice, so no curvature
or derivative bound for the second metric is needed.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry
open Integral.Measure Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Genuine normalized Sobolev transfer between comparable smooth metrics.
The source and target gradient and volume are the actual ones for their
respective metrics. Only pointwise quadratic metric comparison is required. -/
theorem integral_norm_rpow_le_of_metric_comparison
    (g h : SmoothRiemannianMetric I M) {Q S p : ℝ}
    (hQ : 0 < Q) (hS : 0 ≤ S) (hp : 0 < p)
    (hlower : ∀ x : M, ∀ v : TangentSpace I x, g.inner x v v ≤ Q * h.inner x v v)
    (hupper : ∀ x : M, ∀ v : TangentSpace I x, h.inner x v v ≤ Q * g.inner x v v)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hsob : let μ := riemannianVolumeMeasure I M g
      let μ₁ := (μ univ)⁻¹ • μ
      (∫ x, ‖f x‖ ^ (2 * p) ∂μ₁) ^ p⁻¹ ≤
        S * ((∫ x, ‖f x‖ ^ 2 ∂μ₁) + ∫ x, normGradSqFun g f x ∂μ₁)) :
    let ν := riemannianVolumeMeasure I M h
    let ν₁ := (ν univ)⁻¹ • ν
    let c := Q ^ Module.finrank ℝ E
    (∫ x, ‖f x‖ ^ (2 * p) ∂ν₁) ^ p⁻¹ ≤
      (S * c ^ p⁻¹ * c * (1 + Q)) *
        ((∫ x, ‖f x‖ ^ 2 ∂ν₁) + ∫ x, normGradSqFun h f x ∂ν₁) := by
  let μ := riemannianVolumeMeasure I M g
  let ν := riemannianVolumeMeasure I M h
  let μ₁ := (μ univ)⁻¹ • μ
  let ν₁ := (ν univ)⁻¹ • ν
  let c := Q ^ Module.finrank ℝ E
  let J := Real.sqrt c
  have hc : 0 ≤ c := (pow_pos hQ _).le
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : IsFiniteMeasure ν := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace h
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let : ν.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure h
  have hμ0 : μ univ ≠ 0 := isOpen_univ.measure_ne_zero μ ⟨Classical.choice ‹Nonempty M›, mem_univ _⟩
  have hν0 : ν univ ≠ 0 := isOpen_univ.measure_ne_zero ν ⟨Classical.choice ‹Nonempty M›, mem_univ _⟩
  have hμν : μ ≤ ENNReal.ofReal J • ν := volumeMeasure_le h g hQ hlower
  have hνμ : ν ≤ ENNReal.ofReal J • μ := volumeMeasure_le g h hQ hupper
  have hjj : ENNReal.ofReal J * ENNReal.ofReal J = ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt hc]
  have hμν₁ : μ₁ ≤ ENNReal.ofReal c • ν₁ := by
    simpa only [hjj] using Measure.normalized_le_of_mutual_le μ ν hμ0 hν0 hμν hνμ
  have hνμ₁ : ν₁ ≤ ENNReal.ofReal c • μ₁ := by
    simpa only [hjj] using Measure.normalized_le_of_mutual_le ν μ hν0 hμ0 hνμ hμν
  have him (a : M → ℝ) (ha : Continuous a) : Integrable a μ₁ :=
    (ha.integrable_of_hasCompactSupport
      (μ := μ) (isClosed_tsupport _).isCompact).smul_measure (ENNReal.inv_ne_top.mpr hμ0)
  have hin (a : M → ℝ) (ha : Continuous a) : Integrable a ν₁ :=
    (ha.integrable_of_hasCompactSupport
      (μ := ν) (isClosed_tsupport _).isCompact).smul_measure (ENNReal.inv_ne_top.mpr hν0)
  have cmp {η θ : Measure M} (hηθ : η ≤ ENNReal.ofReal c • θ)
      (a : M → ℝ) (hi : Integrable a θ) (hn : ∀ x, 0 ≤ a x) :
      (∫ x, a x ∂η) ≤ c * ∫ x, a x ∂θ := by
    have hh := integral_mono_measure hηθ (Filter.Eventually.of_forall hn)
      (hi.smul_measure ENNReal.ofReal_ne_top)
    rwa [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul] at hh
  have hpow : Continuous (fun x => ‖f x‖ ^ (2 * p)) :=
    hf.continuous.norm.rpow_const (fun _ => Or.inr (by positivity))
  have htop := cmp hνμ₁ _ (him _ hpow) (fun x => Real.rpow_nonneg (norm_nonneg _) _)
  have hf2 := cmp hμν₁ _ (hin _ (hf.continuous.norm.pow 2)) (fun x => sq_nonneg ‖f x‖)
  change (∫ x, ‖f x‖ ^ 2 ∂μ₁) ≤ c * ∫ x, ‖f x‖ ^ 2 ∂ν₁ at hf2
  have hgrad : (∫ x, normGradSqFun g f x ∂μ₁) ≤
      Q * c * ∫ x, normGradSqFun h f x ∂ν₁ := by
    calc
      _ ≤ Q * ∫ x, normGradSqFun h f x ∂μ₁ := by
        rw [← integral_const_mul]
        exact integral_mono (him _ (normGradSqFun_continuous g hf))
          ((him _ (normGradSqFun_continuous h hf)).const_mul Q)
          (fun x => normGradSqFun_le_mul_of_metric_le g h f x hQ.le (hupper x))
      _ ≤ Q * (c * ∫ x, normGradSqFun h f x ∂ν₁) :=
        mul_le_mul_of_nonneg_left
          (cmp hμν₁ _ (hin _ (normGradSqFun_continuous h hf)) (normGradSqFun_nonneg h f)) hQ.le
      _ = _ := by ring
  have henergy : (∫ x, ‖f x‖ ^ 2 ∂μ₁) + (∫ x, normGradSqFun g f x ∂μ₁) ≤
      c * (1 + Q) * ((∫ x, ‖f x‖ ^ 2 ∂ν₁) + ∫ x, normGradSqFun h f x ∂ν₁) := by
    have hf0 : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂ν₁ := integral_nonneg fun _ => sq_nonneg _
    have hg0 : 0 ≤ ∫ x, normGradSqFun h f x ∂ν₁ :=
      integral_nonneg (normGradSqFun_nonneg h f)
    nlinarith [mul_nonneg hc hg0, mul_nonneg (mul_nonneg hc hQ.le) hf0]
  calc
    _ ≤ (c * ∫ x, ‖f x‖ ^ (2 * p) ∂μ₁) ^ p⁻¹ :=
      Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)
        htop (inv_nonneg.mpr hp.le)
    _ = c ^ p⁻¹ * (∫ x, ‖f x‖ ^ (2 * p) ∂μ₁) ^ p⁻¹ :=
      Real.mul_rpow hc (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)
    _ ≤ c ^ p⁻¹ * (S * ((∫ x, ‖f x‖ ^ 2 ∂μ₁) + ∫ x, normGradSqFun g f x ∂μ₁)) :=
      mul_le_mul_of_nonneg_left hsob (Real.rpow_nonneg hc _)
    _ ≤ c ^ p⁻¹ * (S * (c * (1 + Q) *
        ((∫ x, ‖f x‖ ^ 2 ∂ν₁) + ∫ x, normGradSqFun h f x ∂ν₁))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left henergy hS)
        (Real.rpow_nonneg hc _)
    _ = _ := by ring

end DifferentialGeometry.Geometry

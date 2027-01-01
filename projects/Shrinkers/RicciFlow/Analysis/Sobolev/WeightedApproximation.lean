/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.LpDomination
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lipschitz.Approximation
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz
import DifferentialGeometry.Geometry.Operator.Gradient.LipschitzBound

/-! # Smooth approximation of C1 functions under a bounded probability density

Pinned intrinsic Sobolev approximation controls both function and actual gradient
errors. Positive dimension is required only by that approximation producer.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

open Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure

namespace DifferentialGeometry
section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A compact C1 function has integrable gradient under any finite absolutely continuous measure. -/
lemma integrable_gradient_norm_of_contMDiff
    (g : SmoothRiemannianMetric I M) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 1 h)
    {μ : Measure M} [IsFiniteMeasure μ] (hμ : μ ≪ riemannianVolumeMeasure I M g) :
    Integrable (fun x => Real.sqrt (g.inner x (gradientFun g h x) (gradientFun g h x))) μ := by
  obtain ⟨L, _, hL⟩ := exists_riemannian_lipschitz_of_contMDiff g hh
  have hmeas := Analysis.Sobolev.IntrinsicLp.grad_norm_aesm g
    (Eventually.of_forall (fun x => hh.mdifferentiable (by norm_num) x))
  have hmeas' := hmeas.mono_ac hμ
  apply Integrable.of_bound hmeas' (L : ℝ)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Geometry.Riemannian.grad_norm_le_lip g hL (hh.mdifferentiable (by norm_num) x)

variable [NeZero (Module.finrank ℝ E)]

/-- Smooth functions approximate C1 data and their intrinsic gradients under a bounded density. -/
theorem exists_contMDiff_integral_errors_le
    (g : SmoothRiemannianMetric I M) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 1 h)
    {μ : Measure M} [IsProbabilityMeasure μ] {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hμ : μ ≤ c • riemannianVolumeMeasure I M g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ ∧
      (∫ x, |h x-φ x| ∂μ) ≤ δ ∧
      (∫ x, Real.sqrt (g.inner x (gradientFun g (fun y => h y-φ y) x)
        (gradientFun g (fun y => h y-φ y) x)) ∂μ) ≤ δ := by
  let D : ℝ := (c ^ ((1 : ℝ)/2)).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  let η : ℝ := δ/(D+1)
  have hη : 0 < η := div_pos hδ (by positivity)
  have hsmall : D*η ≤ δ := by
    dsimp [η]
    apply (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)) hη.le).trans
    rw [mul_div_cancel₀ _ (by positivity : D+1 ≠ 0)]
  obtain ⟨L, _, hL⟩ := exists_riemannian_lipschitz_of_contMDiff g hh
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hh.continuous.nnnorm.continuousOn
  have hB' (x : M) : ‖h x‖₊ ≤ B := hB (mem_image_of_mem _ (mem_univ x))
  obtain ⟨φ, hφ, _, hval, hgrad⟩ := Analysis.Sobolev.IntrinsicLp.exists_smooth_support g
    hL hB' isOpen_univ (subset_univ _) hη
  have hv := integral_norm_le_of_eLpNorm_two_le hc hμ hη.le hval
  have hg := integral_norm_le_of_eLpNorm_two_le hc hμ hη.le hgrad
  refine ⟨φ, hφ, ?_, ?_⟩
  · simpa only [Real.norm_eq_abs] using hv.2.trans hsmall
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      ← Geometry.Connection.gradient_eq_gradFun] using hg.2.trans hsmall

end
end DifferentialGeometry

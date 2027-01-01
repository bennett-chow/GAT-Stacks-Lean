/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Integration.OrthonormalParametricVolume
import Mathlib.MeasureTheory.Function.L1Space.Integrable


/-! # Quantitative integration under an actual parametrization

Two-sided Jacobian bounds compare nonnegative integrals without hiding infinite
integrals behind totalized real integration. The metric volume is unchanged.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal NNReal
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable [MeasurableSpace E] [BorelSpace E]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual two-sided Jacobian bounds compare the corresponding nonnegative
integrals, including infinite integrals and zero lower bounds. -/
theorem lintegral_image_param_orthonormal_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1)
    (b : OrthonormalBasis ι ℝ E) {S : Set E}
    (hS : MeasurableSet S) (hsource : S ⊆ Ψ.source)
    (c C : ℝ≥0)
    (hc : ∀ z ∈ S, (c : ℝ) ≤ orthonormalParamDensity g Ψ b z)
    (hC : ∀ z ∈ S, orthonormalParamDensity g Ψ b z ≤ (C : ℝ))
    (φ : M → ℝ≥0∞) :
    (c : ℝ≥0∞) * (∫⁻ z in S, φ (Ψ z) ∂volume) ≤
        ∫⁻ q in Ψ '' S, φ q ∂riemannianVolumeMeasure I M g ∧
      (∫⁻ q in Ψ '' S, φ q ∂riemannianVolumeMeasure I M g) ≤
        (C : ℝ≥0∞) * (∫⁻ z in S, φ (Ψ z) ∂volume) := by
  borelize E
  rw [lintegral_image_param_orthonormal g Ψ b φ hS hsource]
  constructor
  · rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    apply lintegral_mono_ae
    exact ae_restrict_of_forall_mem hS fun z hz => mul_le_mul_left
      (by simpa only [ENNReal.ofReal_coe_nnreal] using
        ENNReal.ofReal_le_ofReal (hc z hz)) _
  · rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    apply lintegral_mono_ae
    exact ae_restrict_of_forall_mem hS fun z hz => mul_le_mul_left
      (by simpa only [ENNReal.ofReal_coe_nnreal] using
        ENNReal.ofReal_le_ofReal (hC z hz)) _

/-- A positive lower Jacobian bound transports actual integrability on any
measurable subset of the coordinate source, without a compactness assumption. -/
theorem integrableOn_comp_parametrization_of_density_lower_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : SmoothRiemannianMetric I M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1)
    (b : OrthonormalBasis ι ℝ E) {S : Set E}
    (hS : MeasurableSet S) (hsource : S ⊆ Ψ.source)
    {c : ℝ} (hc : 0 < c)
    (hJ : ∀ z ∈ S, c ≤ orthonormalParamDensity g Ψ b z)
    {f : M → F} (hf : IntegrableOn f (Ψ '' S) (riemannianVolumeMeasure I M g)) :
    IntegrableOn (fun z => f (Ψ z)) S volume := by
  borelize E
  have hJf := (integrableOn_image_param_orthonormal_iff g Ψ b f
    hS hsource hf.aestronglyMeasurable).mp hf
  have hcont := (continuousOn_orthonormalParamDensity g b Ψ.open_source
    Ψ.contMDiffOn_toFun).mono hsource
  have hne (z : E) (hz : z ∈ S) : orthonormalParamDensity g Ψ b z ≠ 0 :=
    (hc.trans_le (hJ z hz)).ne'
  have hmeas := (hcont.inv₀ hne).aestronglyMeasurable (μ := volume) hS
  have hbound : ∀ᵐ z ∂volume.restrict S,
      ‖(orthonormalParamDensity g Ψ b z)⁻¹‖ ≤ c⁻¹ :=
    ae_restrict_of_forall_mem hS fun z hz => by
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hc.le.trans (hJ z hz)))]
      exact inv_anti₀ hc (hJ z hz)
  apply (hJf.bdd_smul c⁻¹ hmeas hbound).congr
  exact ae_restrict_of_forall_mem hS fun z hz => by
    change (orthonormalParamDensity g Ψ b z)⁻¹ •
      (orthonormalParamDensity g Ψ b z • f (Ψ z)) = f (Ψ z)
    rw [smul_smul, inv_mul_cancel₀ (hne z hz), one_smul]

/-- Positive lower and upper Jacobian bounds give two-sided real integral
comparison, with integrability of the pullback proved as part of the conclusion. -/
theorem integral_image_param_orthonormal_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1)
    (b : OrthonormalBasis ι ℝ E) {S : Set E}
    (hS : MeasurableSet S) (hsource : S ⊆ Ψ.source)
    {c C : ℝ} (hc : 0 < c)
    (hJlo : ∀ z ∈ S, c ≤ orthonormalParamDensity g Ψ b z)
    (hJhi : ∀ z ∈ S, orthonormalParamDensity g Ψ b z ≤ C)
    {f : M → ℝ} (hf : IntegrableOn f (Ψ '' S) (riemannianVolumeMeasure I M g))
    (hnonneg : ∀ q ∈ Ψ '' S, 0 ≤ f q) :
    IntegrableOn (fun z => f (Ψ z)) S volume ∧
      c * (∫ z in S, f (Ψ z) ∂volume) ≤
        ∫ q in Ψ '' S, f q ∂riemannianVolumeMeasure I M g ∧
      (∫ q in Ψ '' S, f q ∂riemannianVolumeMeasure I M g) ≤
        C * (∫ z in S, f (Ψ z) ∂volume) := by
  borelize E
  have hv := integrableOn_comp_parametrization_of_density_lower_bound
    g Ψ b hS hsource hc hJlo hf
  have hJf := (integrableOn_image_param_orthonormal_iff g Ψ b f
    hS hsource hf.aestronglyMeasurable).mp hf
  refine ⟨hv, ?_, ?_⟩
  · rw [integral_image_param_orthonormal g Ψ b f hS hsource hf.aestronglyMeasurable,
      ← integral_const_mul]
    apply integral_mono_ae (hv.const_mul c) hJf
    exact ae_restrict_of_forall_mem hS fun z hz =>
      mul_le_mul_of_nonneg_right (hJlo z hz) (hnonneg _ ⟨z, hz, rfl⟩)
  · rw [integral_image_param_orthonormal g Ψ b f hS hsource hf.aestronglyMeasurable,
      ← integral_const_mul]
    apply integral_mono_ae hJf (hv.const_mul C)
    exact ae_restrict_of_forall_mem hS fun z hz =>
      mul_le_mul_of_nonneg_right (hJhi z hz) (hnonneg _ ⟨z, hz, rfl⟩)

end DifferentialGeometry.Integral.Measure
end

/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Integration.ParametricL2

import HarmonicMaps.Analysis.Integration.ParametricIntegralBounds

/-! # Quantitative L2 transport under a lower Jacobian bound

The actual image and metric volume are retained. Finiteness of the squared
norm integral is proved, including on the entire parametrization source.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open scoped Manifold Topology ContDiff
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable [MeasurableSpace E] [BorelSpace E]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A lower Jacobian bound gives a real integral estimate only after actual
integrability of the pullback has been established. -/
theorem integral_comp_parametrization_le_of_density_lower_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1)
    (b : OrthonormalBasis ι ℝ E) {S : Set E}
    (hS : MeasurableSet S) (hsource : S ⊆ Ψ.source)
    {c : ℝ} (hc : 0 < c)
    (hJ : ∀ z ∈ S, c ≤ orthonormalParamDensity g Ψ b z)
    {f : M → ℝ} (hf : IntegrableOn f (Ψ '' S) (riemannianVolumeMeasure I M g))
    (hnonneg : ∀ q ∈ Ψ '' S, 0 ≤ f q) :
    (∫ z in S, f (Ψ z) ∂volume) ≤
      (∫ q in Ψ '' S, f q ∂riemannianVolumeMeasure I M g) / c := by
  borelize E
  have hv := integrableOn_comp_parametrization_of_density_lower_bound
    g Ψ b hS hsource hc hJ hf
  have hJf := (integrableOn_image_param_orthonormal_iff g Ψ b f
    hS hsource hf.aestronglyMeasurable).mp hf
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm, integral_image_param_orthonormal g Ψ b f hS hsource
    hf.aestronglyMeasurable, ← integral_const_mul]
  apply integral_mono_ae (hv.const_mul c) hJf
  exact ae_restrict_of_forall_mem hS fun z hz =>
    mul_le_mul_of_nonneg_right (hJ z hz) (hnonneg _ ⟨z, hz, rfl⟩)

/-- A uniform positive Jacobian lower bound gives L2 transport on every
measurable coordinate subset, with no relatively compact restriction. -/
theorem memLp_two_comp_parametrization_of_density_lower_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : SmoothRiemannianMetric I M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1)
    (b : OrthonormalBasis ι ℝ E) {S : Set E}
    (hS : MeasurableSet S) (hsource : S ⊆ Ψ.source)
    {c : ℝ} (hc : 0 < c)
    (hJ : ∀ z ∈ S, c ≤ orthonormalParamDensity g Ψ b z)
    {f : M → F} (hf : MemLp f 2 (riemannianVolumeMeasure I M g)) :
    MemLp (fun z => f (Ψ z)) 2 (volume.restrict S) := by
  borelize E
  have : IsLocallyFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hm := (locallyIntegrableOn_comp_parametrization g Ψ
    (hf.locallyIntegrable (by norm_num))).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono hsource le_rfl)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  exact integrableOn_comp_parametrization_of_density_lower_bound g Ψ b hS hsource
    hc hJ hf.norm.integrable_sq.integrableOn

/-- The squared L2 norm changes by at most the reciprocal lower Jacobian,
for the original function and actual chart image. -/
theorem integral_norm_sq_comp_parametrization_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Type*} [NormedAddCommGroup F]
    (g : SmoothRiemannianMetric I M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1)
    (b : OrthonormalBasis ι ℝ E) {S : Set E}
    (hS : MeasurableSet S) (hsource : S ⊆ Ψ.source)
    {c : ℝ} (hc : 0 < c)
    (hJ : ∀ z ∈ S, c ≤ orthonormalParamDensity g Ψ b z)
    {f : M → F} (hf : MemLp f 2 (riemannianVolumeMeasure I M g)) :
    (∫ z in S, ‖f (Ψ z)‖ ^ 2 ∂volume) ≤
      (∫ q in Ψ '' S, ‖f q‖ ^ 2 ∂riemannianVolumeMeasure I M g) / c := by
  exact integral_comp_parametrization_le_of_density_lower_bound g Ψ b hS hsource
    hc hJ hf.norm.integrable_sq.integrableOn (fun q _ => sq_nonneg ‖f q‖)

end DifferentialGeometry.Integral.Measure
end

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Kernel.EuclideanEntropy
import RicciFlow.Geometry.Measure.Pullback
import RicciFlow.MeasureTheory.Information.ShiftedEntropy
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean

/-! # Shifted Gaussian entropy in an actual Euclidean metric model

An actual Euclidean diffeomorphism with its pullback metric supplies the
volume, integrability and exact shifted Gaussian potential integral.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual pulled-back Gaussian has shifted entropy integral `n/2+C`.
The nonnegative integral retains its ordinary finite value by genuine Gaussian
integrability; the Euclidean model may have dimension zero. -/
theorem lintegral_shiftedEntropyDensity_pullback_heatKernel
    (e : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E) {tau C : ℝ} (htau : 0 < tau) (hC : 0 ≤ C) :
    (∫⁻ x, ENNReal.ofReal (shiftedEntropyDensity
      ((Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * tau)) C
      (heatKernel tau (e x)))
      ∂riemannianVolumeMeasure I M (Diffeomorph.pullbackMetricCross euclideanMetric e)) =
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / 2 + C) := by
  let mu := riemannianVolumeMeasure I M
    (Diffeomorph.pullbackMetricCross euclideanMetric e)
  let u : M → ℝ := fun x => heatKernel tau (e x)
  let F : M → ℝ := fun x => ‖e x‖ ^ 2 / (4 * tau)
  have hp := Diffeomorph.measurePreserving_pullbackMetricCross euclideanMetric e
  rw [riemannianVolumeMeasure_euclideanMetric] at hp
  have hk := heatKernel_integrable_all_dimensions (V := E) htau
  have hf := heatKernel_potential_integrable (V := E) htau
  have hui : Integrable u mu := (hp.integrable_comp hk.aestronglyMeasurable).mpr hk
  have hfi : Integrable (fun x => F x * u x) mu :=
    (hp.integrable_comp hf.aestronglyMeasurable).mpr hf
  have hmass : (∫ x, u x ∂mu) = 1 := by
    rw [hp.integral_comp e.toHomeomorph.measurableEmbedding, integral_heatKernel htau]
  have hmean : (∫ x, F x * u x ∂mu) = (Module.finrank ℝ E : ℝ) / 2 := by
    rw [hp.integral_comp e.toHomeomorph.measurableEmbedding
      (fun x : E => (‖x‖ ^ 2 / (4 * tau)) * heatKernel tau x),
      integral_heatKernel_potential htau]
  have hnn (x : M) : 0 ≤ (F x + C) * u x :=
    mul_nonneg (add_nonneg (div_nonneg (sq_nonneg _) (by positivity)) hC)
      (heatKernel_nonneg htau _)
  have heq (x : M) : shiftedEntropyDensity
      ((Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * tau)) C
      (heatKernel tau (e x)) = (F x + C) * u x := by
    dsimp only [F, u]
    rw [heatKernel_eq_exp_potential htau (e x), shiftedEntropyDensity_eq]
  simp_rw [heq]
  rw [lintegral_shifted_potential_eq mu u F C hui hfi hmass hnn, hmean]

end DifferentialGeometry.Analysis.Parabolic.Euclidean

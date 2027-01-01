/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.HessianIntegrability
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.MeasureTheory.SqrtMean

/-! Actual Hessian L1 mass from normalized invariant Hessian L2 energy. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}
  [IsFiniteMeasureOnCompacts μ]

/-- A compact smooth buffer supplies integrability, and normalized invariant
Hessian L2 energy controls the actual unnormalized Hessian-norm mass. The
statement also covers zero-mass regions without a noncollapse premise. -/
theorem lintegral_hessian_norm_le_mass_mul_of_normalized_energy
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U K V : Set M}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hVK : V ⊆ K)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : (∫ x, normSq0S g x 2 (hessTensorAt g f x) ∂μ[|V]) ≤ ε ^ 2) :
    (∫⁻ x in V, ENNReal.ofReal (Real.sqrt (normSq0S g x 2 (hessTensorAt g f x))) ∂μ) ≤
      μ V * ENNReal.ofReal ε := by
  by_cases hV0 : μ V = 0
  · rw [Measure.restrict_eq_zero.mpr hV0, lintegral_zero_measure, hV0, zero_mul]
  have hVfin : μ V ≠ ⊤ := ((measure_mono hVK).trans_lt hK.measure_lt_top).ne
  let : IsProbabilityMeasure μ[|V] :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hV0 hVfin
  have hint : Integrable (fun x => normSq0S g x 2 (hessTensorAt g f x)) μ[|V] := by
    have hi := integrableOn_normSq_hessTensorAt_of_contMDiffOn g hU hK hKU hVK hf (μ := μ)
    simpa only [ProbabilityTheory.cond, Measure.restrict_apply_univ] using hi.to_average
  have hmean := lintegral_sqrt_le_of_integral_le_sq hint
    (Eventually.of_forall fun x => normSq0S_nonneg g x 2 _) hε hE
  have heq :
      (∫⁻ x in V, ENNReal.ofReal (Real.sqrt (normSq0S g x 2 (hessTensorAt g f x))) ∂μ) =
      μ V * ∫⁻ x, ENNReal.ofReal (Real.sqrt (normSq0S g x 2 (hessTensorAt g f x))) ∂μ[|V] := by
    simp only [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    rw [← mul_assoc, ENNReal.mul_inv_cancel hV0 hVfin, one_mul]
  rw [heq]
  exact mul_le_mul' le_rfl hmean
end DifferentialGeometry

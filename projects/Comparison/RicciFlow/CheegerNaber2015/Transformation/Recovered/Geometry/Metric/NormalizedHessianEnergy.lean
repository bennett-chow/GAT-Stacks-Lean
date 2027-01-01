/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.HessianIntegrability
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.HessianEnergy
import Mathlib.Probability.ConditionalProbability

/-! Local regularity supplies the integrability of normalized Hessian energy. -/
noncomputable section
namespace DifferentialGeometry
open Bundle Manifold Matrix Finset MeasureTheory Set
open Geometry.Operator Geometry.Connection Tensor0SBundle
open scoped Manifold ContDiff ProbabilityTheory Matrix.Norms.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]

/-- Smoothness on an open neighborhood of a compact buffer supplies all
integrability needed for the normalized invariant Hessian comparison. -/
theorem integral_cond_normSq_hessTensorAt_le_of_contMDiffOn
    (g : SmoothRiemannianMetric I M) {U K S : Set M}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hSK : S ⊆ K)
    (hS : MeasurableSet S) {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : IsUnit A)
    (u : Fin k → M → ℝ) (hu : ∀ b, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u b) U) (i : Fin k) :
    (∫ x, normSq0S g x 2 (hessTensorAt g (u i) x) ∂μ[|S]) ≤ ‖A⁻¹‖ ^ 2 *
      ∑ j, ∫ x, normSq0S g x 2
        (hessTensorAt g (fun y => ∑ b, A j b * u b y) x) ∂μ[|S] := by
  have hint {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) :
      Integrable (fun x => normSq0S g x 2 (hessTensorAt g f x)) μ[|S] := by
    have hi := integrableOn_normSq_hessTensorAt_of_contMDiffOn g hU hK hKU hSK hf (μ := μ)
    simpa only [Measure.restrict_apply_univ, ProbabilityTheory.cond] using hi.to_average
  apply integral_normSq_hessTensorAt_le_inv_norm_sq_mul_sum g A hA u
  · exact ProbabilityTheory.ae_cond_of_forall_mem hS fun x hx b =>
      ((hu b).contMDiffAt (hU.mem_nhds (hKU (hSK hx)))).of_le (by simp)
  · intro j
    apply hint
    apply contMDiffOn_finsetSum
    intro b _
    exact contMDiffOn_const.mul (hu b)
  · exact hint (hu i)
end DifferentialGeometry

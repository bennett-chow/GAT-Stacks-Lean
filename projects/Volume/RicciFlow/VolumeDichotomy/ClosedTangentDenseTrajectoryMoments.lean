/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.NaturalConvergence
import RicciFlow.Bamler.MetricFlow.HeatFlow
import RicciFlow.Bamler.MetricFlow.Soliton
import RicciFlow.MeasureTheory.WassersteinOne.LowerSemicontinuity

/-! # Closed first-moment sublevels for trajectories in the same metric flow

This gives the extension from regular trajectories in Bamler III, arXiv v2,
Claim `Cl_HK_no_drift_a`, on the identification used in the proof of
`Thm_metric_soliton_limit_main`. Both time slices use the same model point.
-/
noncomputable section
open Set MeasureTheory MeasureTheory.ProbabilityMeasure Bamler Bamler.MetricFlow
open scoped ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy
variable {I : Set ℝ}

/-- Along any pair of continuously parametrized slices, the Dirac-to-kernel
first-moment sublevel is closed, including when the two times coincide. -/
theorem isClosed_dirac_kernel_moment_sublevel (F : MetricFlow.{u} I)
    (s t : I) (hst : s ≤ t) {X : Type v} [TopologicalSpace X]
    (a : X → F.Slice s) (b : X → F.Slice t) (ha : Continuous a) (hb : Continuous b)
    (D : ℝ≥0∞) :
    IsClosed {x | (∫⁻ z, edist (a x) z ∂F.kernel s t hst (b x)) ≤ D} := by
  have h := lowerSemicontinuous_wassersteinOnePrimal.comp
    (((F.continuous_kernelProbability s s le_rfl).comp ha).prodMk
      ((F.continuous_kernelProbability s t hst).comp hb))
  have closed := h.isClosed_preimage D
  simp only [preimage, Function.comp_apply, mem_Iic, F.kernelProbability_self,
    wassersteinOnePrimal_dirac] at closed
  simpa only [MetricFlow.kernelProbability, Measure.coe_toProbabilityMeasure] using closed

/-- A bound proved on a regular set extends to its entire closure without a
loss in the drift coefficient, for the actual heat kernels of this soliton. -/
theorem solitonModel_first_moment_on_closure
    {hI : IsSolitonTimes I} {F : MetricFlow.{u} I} {μ : F.ConjugateHeatFlow}
    {X : Type v} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (S : SolitonModel hI F μ X) (s t : I) (hst : s ≤ t) (U : Set X) (D : ℝ≥0∞)
    (bound : ∀ x ∈ U, (∫⁻ z, edist (S.phiInv s x) z ∂F.kernel s t hst (S.phiInv t x)) ≤ D) :
    ∀ x ∈ closure U, (∫⁻ z, edist (S.phiInv s x) z ∂F.kernel s t hst (S.phiInv t x)) ≤ D := by
  have lip (q : I) : LipschitzWith (solitonScale q) (S.phiInv q) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [S.dist_eq, S.phi_phiInv, S.phi_phiInv]
  exact closure_minimal (fun x hx => bound x hx)
    (isClosed_dirac_kernel_moment_sublevel F s t hst _ _
      (lip s).continuous (lip t).continuous D)

end RicciFlow.VolumeDichotomy

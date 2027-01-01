/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeTargetContinuity
import RicciFlow.HeatTensors.HodgeSmoothEnergy
import DifferentialGeometry.Geometry.Metric.Evaluation

/-! The constructed target velocity is a genuine finite-energy competitor
for source variation of the heat measure, with kinetic energy A(v,v). -/

noncomputable section
open Set Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open RicciFlow.Analysis RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open RicciFlow.Geometry.Metric RicciFlow.Bamler.Score
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff InnerProductSpace

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s t))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)
  {K : KernelFunction M} (hK : IsEvolvingHeatKernel g s t K)

/-- The analytic Hodge energy is exactly the kinetic energy of the
constructed smooth target velocity in the actual earlier metric. -/
theorem hodgeHeatEnergyForm_eq_velocity_energy (x : M) (v : TangentSpace I x) :
    hodgeHeatEnergyForm g hst hg hflow hK x v v =
      ∫ y, (g s).inner y (oneFormHeatTargetVelocity g hst hg hflow hK x v y)
        (oneFormHeatTargetVelocity g hst hg hflow hK x v y)
        ∂conjugateKernelMeasure g K t x s := by
  rw [hodgeHeatEnergyForm_eq_target_energy]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [normSq0S_eq_inner, inner0S_one_eq_cotangent, cotangentInner_eq_sharp]
  rfl

/-- The actual smooth target velocity has finite kinetic energy and
satisfies the score continuity identity against every smooth scalar test. -/
theorem oneFormHeatTargetVelocity_admissible (x : M) (v : TangentSpace I x) :
    Integrable (fun y => (g s).inner y
      (oneFormHeatTargetVelocity g hst hg hflow hK x v y)
      (oneFormHeatTargetVelocity g hst hg hflow hK x v y))
      (conjugateKernelMeasure g K t x s) ∧
    ∀ h : C^∞⟮I, M; ℝ⟯,
      Integrable (fun y => (g s).inner y (gradFun (g s) h y)
        (oneFormHeatTargetVelocity g hst hg hflow hK x v y))
        (conjugateKernelMeasure g K t x s) ∧
      (∫ y, (g s).inner y (gradFun (g s) h y)
        (oneFormHeatTargetVelocity g hst hg hflow hK x v y)
        ∂conjugateKernelMeasure g K t x s) =
          ∫ y, h y * kernelScore K t s x v y ∂conjugateKernelMeasure g K t x s := by
  let : IsProbabilityMeasure (conjugateKernelMeasure g K t x s) :=
    hK.isProbabilityMeasure_conjugate le_rfl hst.le le_rfl x
  let V := oneFormHeatTargetVelocity g hst hg hflow hK x v
  have hVV := DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner (g s) V V
  refine ⟨hVV.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), fun h => ?_⟩
  have hc := DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner (g s) (gradG (g s) h) V
  have hcont : Continuous (fun y => (g s).inner y (gradFun (g s) h y) (V y)) := by
    simpa only [grad_g_apply] using hc.continuous
  refine ⟨hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
  refine (integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))).trans
    (oneFormHeatTargetForm_pairing_eq_score g hst hg hflow hK x v h)
  rw [← tangentSectionAction_covectorSharp, tangentSectionAction_eq_inner_grad_g, grad_g_apply]
  exact (g s).symm y _ _

end RicciFlow.HeatTensors

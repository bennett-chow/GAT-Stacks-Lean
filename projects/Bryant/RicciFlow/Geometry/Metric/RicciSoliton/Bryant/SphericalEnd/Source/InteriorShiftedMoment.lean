/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorPotentialMean

/-! # The positive, shifted first moment on the actual smooth closed source -/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.HeatKernelBootstrap
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact nonzero
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (E : InteriorTangentSequence B t Q)


/-- The shifted moments in nonnegative extended reals converge to the Nash value.
All integrability is on the actual compact stage with its original conjugate kernel. -/
theorem tendsto_physical_shiftedMoment {s b : ℝ} (hs : s < 0)
    (hb : ∀ᶠ i in atTop, ∀ y : S.Space, -b ≤ kernelPotential (E.slabSolution i).base.metric
      (E.zoomKernel i) s 0 (E.point i).val y) :
    Tendsto (fun i => let g := (E.slabSolution i).base.metric
      let K := E.zoomKernel i
      let p := (E.point i).val
      ∫⁻ x, ENNReal.ofReal (kernelPotential g K s 0 p x + b) ∂conjugateKernelMeasure g K 0 p s)
      atTop (𝓝 (ENNReal.ofReal (E.entropy + 2 + b))) := by
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((E.tendsto_physical_potential_mean hs).add_const b)
  apply h.congr'
  filter_upwards [hb,E.eventually_subset_window s 0 (fun _ hv => hv.2)] with i hi hw
  let g := (E.slabSolution i).base.metric
  let K := E.zoomKernel i
  let p := (E.point i).val
  let f := kernelPotential g K s 0 p
  let m := conjugateKernelMeasure g K 0 p s
  let : IsProbabilityMeasure m := (E.slab_kernel i s 0 hs hw).isProbabilityMeasure_conjugate
    le_rfl hs.le le_rfl p
  have hf : Continuous f := (kernelPotential_contMDiff (E.slab_kernel i s 0 hs hw)
    le_rfl hs le_rfl p).continuous
  have hfi : Integrable f m :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ENNReal.ofReal ((∫ x, f x ∂m) + b) = ∫⁻ x, ENNReal.ofReal (f x + b) ∂m
  have hsft : Integrable (fun x => f x + b) m := hfi.add (integrable_const b)
  have hpos : 0 ≤ᵐ[m] fun x => f x + b := Eventually.of_forall fun x =>
    show 0 ≤ f x + b from by linarith only [show -b ≤ f x from hi x]
  rw [← ofReal_integral_eq_lintegral_ofReal hsft hpos,integral_add hfi (integrable_const b)]
  simp

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence

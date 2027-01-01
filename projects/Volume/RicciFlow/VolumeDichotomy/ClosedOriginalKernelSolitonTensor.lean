/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentSolitonTensorLimit
import RicciFlow.VolumeDichotomy.ClosedTangentSolitonTensorPullback
import RicciFlow.VolumeDichotomy.RegularSliceCompactMass

/-! # The actual closed soliton tensor on a prescribed comparison slice -/
noncomputable section
open Set Filter Function DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.SmoothFlow RicciFlow.Geometry RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Smooth convergence of metrics and genuine kernel densities at one strict
earlier slice gives convergence of the entire physical soliton defect at
each chart point. Kernel smoothness and positivity on the source follow
from the depths of the prescribed closed rows. -/
theorem actual_kernel_soliton_tensor_on_comparison
    {s : ℝ} (hs : s < h) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (g : SmoothRiemannianMetric (𝓡 d) M) (e : ℕ → M → N)
    (he : ∀ i, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (e i))
    (hg : MetricCInfConvergenceOnCompacts
      (fun i => localPullMetric (P.metric (σ i) s) (e i) (he i)) g g)
    (v : M → ℝ) (hv : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ v) (hp : ∀ z, 0 < v z)
    (x : M) (hj : MapCInfConvergenceOnCompacts (extChartAt (𝓡 d) x).target
      (fun i => scalarOnE (I := 𝓡 d) x (P.sliceKernelDensity s (σ i) ∘ e i))
      (scalarOnE (I := 𝓡 d) x v)) :
    let K i := heatKernelOverOfLocallySmooth (P.metric (σ i)) ordConnected_Icc
      (P.ricciFlow (σ i)).locallySmooth
    let c := (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(h-s))
    let coeff := 1 / (2*(h-s))
    let f i := kernelPotential (P.metric (σ i)) (K i) s h (P.pole (σ i))
    Tendsto (fun i => let m := P.metric (σ i) s
        normSq0S m (e i x) 2 (metricRicciAt m (e i x) + hessTensorAt m (f i) (e i x) -
          coeff • metricTensor0S m (e i x))) atTop
      (𝓝 (normSq0S g x 2 (metricRicciAt g x + hessTensorAt g (fun y => -Real.log (v y) - c) x -
        coeff • metricTensor0S g x))) := by
  intro K c coeff f
  let k i := P.sliceKernelDensity s (σ i)
  let m i := localPullMetric (P.metric (σ i) s) (e i) (he i)
  have depth := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (P.depth_tendsto.comp hσ.tendsto_atTop)
  have regular : ∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (k i) ∧
      (∀ y, 0 < k i y) ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f i) := by
    filter_upwards [depth.eventually (eventually_gt_atTop (-s))] with i hi
    let q := -((P.depth (σ i) : ℝ) + 1)
    have hq : q ≤ s := by dsimp only [q]; change -s < (P.depth (σ i) : ℝ) at hi; linarith
    have hall := hq.trans hs.le
    have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric (σ i))
      ordConnected_Icc (P.ricciFlow (σ i)).locallySmooth q (left_mem_Icc.mpr hall) h
      (right_mem_Icc.mpr hall) hall
    exact ⟨(hK.smooth.contMDiff_spatial hq hs le_rfl).comp (contMDiff_const.prodMk contMDiff_id),
      hK.positive s h hq hs le_rfl (P.pole (σ i)),
      kernelPotential_contMDiff hK hq hs le_rfl (P.pole (σ i))⟩
  have h := closedTangent_soliton_tensor_tendsto_of_density_jets m g g hg x
    (fun i => k i ∘ e i) v (regular.mono fun i hi =>
      ⟨hi.1.comp (he i).contMDiff, fun y => hi.2.1 (e i y)⟩) hv hp hj c coeff
  apply h.congr'
  filter_upwards [regular] with i hi
  exact closedTangent_soliton_tensor_norm_localPull (P.metric (σ i) s) (e i) (he i)
    ⟨f i, hi.2.2⟩ x coeff

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

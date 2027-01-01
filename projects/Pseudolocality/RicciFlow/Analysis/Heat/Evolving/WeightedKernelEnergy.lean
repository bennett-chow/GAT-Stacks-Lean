/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import RicciFlow.Analysis.Parabolic.WeightedEnergy.ExponentialEndpointBound
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # Actual closed-kernel weighted energy for continuous initial data -/
noncomputable section
open Bundle Manifold MeasureTheory Set DifferentialGeometry Filter
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual kernel integral satisfies the sharp squared-energy bound already
for continuous initial data. Its original initial value and original slice
volumes are retained; no differentiability of the datum is imposed. -/
theorem kernelEvolution_exponential_energy_le
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t k θ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : LocallySmoothOn g (Icc a b))
    (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) {φ ψ : M → ℝ} (hφ : Continuous φ)
    (hψ : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (ψ ∘ (extChartAt I α).symm))
    (hgrad : ∀ r ∈ Ioo s t, ∀ᵐ x ∂riemannianVolumeMeasure I M (g r),
      (g r).inner x (gradientFun (g r) ψ x) (gradientFun (g r) ψ x) ≤ k)
    (hvol : ∀ r ∈ Ioo s t, ∀ x, (1 / 2) * traceTimeDerivMetric I g r x ≤ θ) :
    (∫ x, Real.exp (2 * ψ x) * kernelEvolution g K s φ t x ^ 2 ∂sliceVolume g t) ≤
      Real.exp ((2 * k + θ) * (t - s)) *
        ∫ x, Real.exp (2 * ψ x) * φ x ^ 2 ∂sliceVolume g s := by
  have hsb : s ∈ Ico a b := ⟨hs, hst.trans_le ht⟩
  let u := kernelEvolution g K s φ
  have hc := hK.solvesContinuousData s hsb φ hφ
  have hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo s t ×ˢ univ) :=
    (hK.smoothPositiveTimeData s hsb φ hφ).mono
      (fun _ h => ⟨⟨h.1.1, h.1.2.le.trans ht⟩, h.2⟩)
  have hgm := hg.contMDiffOn.mono
    (show Ioo s t ×ˢ (univ : Set M) ⊆ Icc a b ×ˢ univ from
      fun _ h => ⟨⟨hs.trans h.1.1.le, h.1.2.le.trans ht⟩, h.2⟩)
  have hdu := (RicciFlow.Geometry.Operator.contMDiffOn_laplacian_of_joint_metric_within_normed
    g hgm hsm).continuousOn
  have h := Parabolic.exponential_weighted_heat_energy_endpoint_le g hst.le
    (hg.mono (fun _ h => ⟨hs.trans h.1, h.2.trans ht⟩)) ψ hψ
    u (fun r => sliceLaplacian g r (u r))
    (hc.continuous.mono (fun _ h => ⟨⟨h.1.1, h.1.2.trans ht⟩, h.2⟩))
    hdu (fun r hr => hc.equation r ⟨hr.1, hr.2.trans_le ht⟩)
    (fun r hr => hsm.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨hr, mem_univ x⟩))
    (fun _ _ _ => rfl) hgrad hvol
  simpa only [u, kernelEvolution_self, sliceVolume] using h

end RicciFlow.Analysis.Heat.Evolving

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.KernelPoisson
import RicciFlow.Analysis.Elliptic.WeightedPoissonParameter

/-! # Source dependence of the actual heat-weighted weak inverse

The metric and both times are fixed. Kernel positivity, normalization and the
proved heat Poincaré inequality supply every analytic assumption of the inverse.
-/

noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Laplacian DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- In source coordinates the actual normalized heat-weighted weak inverse is
smooth in the operator norm on the fixed earlier H1 space and its dual. -/
theorem kernelPoissonForm_inverse_contDiffOn_chart
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)
    (p : M) :
    ContDiffOn ℝ ∞ (fun z => ContinuousLinearMap.inverse
      (weightedPoissonForm (g s)
        (kernelDensity hK has hst htb ((extChartAt I p).symm z))))
      (extChartAt I p).target := by
  let : Nonempty M := ⟨p⟩
  apply contDiffOn_weightedPoissonForm_inverse (g s) (isOpen_extChartAt_target p)
    (fun z => kernelDensity hK has hst htb ((extChartAt I p).symm z))
  · exact (hK.smooth.contMDiff_spatial has hst htb).comp_contMDiffOn
      (((contMDiffOn_extChartAt_symm p).comp contMDiffOn_fst
        (fun _ hz => hz.1)).prodMk contMDiffOn_snd)
  · exact fun z _ y => hK.positive s t has hst htb ((extChartAt I p).symm z) y
  · exact fun z _ => kernelDensity_mass hK has hst htb ((extChartAt I p).symm z)
  · intro z _
    exact ⟨2 * (t-s), by positivity,
      kernelDensity_poincare_H1 hK has hst htb hg hSR ((extChartAt I p).symm z)⟩

end RicciFlow.HeatTensors

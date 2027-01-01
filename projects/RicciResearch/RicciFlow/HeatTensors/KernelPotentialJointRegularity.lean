/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.SpectralJointRegularity
import RicciFlow.HeatTensors.KernelPotentialSobolevRegularity

/-! Joint source and target smoothness of the existing normalized transport
potential at fixed heat times. -/

noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
  (hg : MetricFamilyLocallySmoothOn g a b)
  (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
    -2 * ricciTensor (g q) y V V ≤ deriv (fun r => (g r).inner y V V) q)

/-- The actual mean-zero potential is jointly smooth in source coordinates
and the target point, including every mixed derivative, at fixed heat times. -/
theorem kernelPotential_contMDiffOn_chart (p : M) (v : E) :
    ContMDiffOn (𝓘(ℝ, E).prod I) 𝓘(ℝ, ℝ) ∞ (fun z : E × M =>
      kernelPotential hK has hst htb hg hSR ((extChartAt I p).symm z.1)
        (TensorLieDeriv.tangentConstInChart p v ((extChartAt I p).symm z.1)) z.2)
      ((extChartAt I p).target ×ˢ univ) :=
  contMDiffOn_uncurry_of_smoothScalarToHs (g s) _ _
    (kernelPotentialHs_contDiffOn_chart hK has hst htb hg hSR p v)

end RicciFlow.HeatTensors

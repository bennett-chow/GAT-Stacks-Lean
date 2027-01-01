/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.SpectralContinuousRealization
import RicciFlow.Analysis.Sobolev.SpectralDirectionalDerivative
import RicciFlow.HeatTensors.KernelPotentialSobolevRegularity

/-! The actual transport potential as a continuous function of source and
target, with smooth source dependence in the supremum norm. -/

noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Integral.DivergenceTheorem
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

/-- The original normalized transport potential depends smoothly on source
coordinates in the supremum norm on functions of its earlier target. -/
theorem kernelPotentialContinuous_contDiffOn_chart (p : M) (v : E) :
    ContDiffOn ℝ ∞ (fun z =>
      (kernelPotential hK has hst htb hg hSR ((extChartAt I p).symm z)
        (TensorLieDeriv.tangentConstInChart p v ((extChartAt I p).symm z)) : C(M, ℝ)))
      (extChartAt I p).target :=
  contDiffOn_toContinuousMap_of_smoothScalarToHs (g s) _ _
    (kernelPotentialHs_contDiffOn_chart hK has hst htb hg hSR p v _)

/-- Joint continuity concerns the actual source and target points; both heat
times are fixed. No joint differentiability assertion is implicit here. -/
theorem kernelPotential_continuousOn_chart (p : M) (v : E) :
    ContinuousOn (fun z : E × M =>
      kernelPotential hK has hst htb hg hSR ((extChartAt I p).symm z.1)
        (TensorLieDeriv.tangentConstInChart p v ((extChartAt I p).symm z.1)) z.2)
      ((extChartAt I p).target ×ˢ univ) :=
  continuousOn_uncurry_of_smoothScalarToHs (g s) _ _
    (kernelPotentialHs_contDiffOn_chart hK has hst htb hg hSR p v _).continuousOn

/-- A target derivative along any fixed smooth vector field retains smooth
source dependence in the supremum norm. -/
theorem kernelPotentialDirectional_contDiffOn_chart (p : M) (v : E)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContDiffOn ℝ ∞ (fun z =>
      (⟨tangentSectionAction X (kernelPotential hK has hst htb hg hSR
          ((extChartAt I p).symm z)
          (TensorLieDeriv.tangentConstInChart p v ((extChartAt I p).symm z))),
        (tangentSectionAction_contMDiff X
          (kernelPotential hK has hst htb hg hSR ((extChartAt I p).symm z)
            (TensorLieDeriv.tangentConstInChart p v
              ((extChartAt I p).symm z))).contMDiff).continuous⟩
        : C(M, ℝ))) (extChartAt I p).target := by
  exact contDiffOn_toContinuousMap_of_smoothScalarToHs (g s) _ _
    (contDiffOn_smoothScalarToHs_tangentSectionAction (g s) X _ _ _
      (kernelPotentialHs_contDiffOn_chart hK has hst htb hg hSR p v _))

/-- The actual target directional derivative is jointly continuous in the
source coordinates and target point, at fixed heat times. -/
theorem kernelPotentialDirectional_continuousOn_chart (p : M) (v : E)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContinuousOn (fun z : E × M =>
      mfderiv I 𝓘(ℝ, ℝ)
        (kernelPotential hK has hst htb hg hSR ((extChartAt I p).symm z.1)
          (TensorLieDeriv.tangentConstInChart p v ((extChartAt I p).symm z.1))) z.2 (X z.2))
      ((extChartAt I p).target ×ˢ univ) := by
  exact continuousOn_uncurry_of_smoothScalarToHs (g s) _ _
    (contDiffOn_smoothScalarToHs_tangentSectionAction (g s) X _ _ _
      (kernelPotentialHs_contDiffOn_chart hK has hst htb hg hSR p v _)).continuousOn

end RicciFlow.HeatTensors

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Kernel.NashLogGradient
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution

/-! # Logarithmic gradient bounds from actual interval geometry

Bamler I, arXiv:2008.07093v3, Theorem 7.5 (`Thm_HK_gradient_bound`).
The same original kernel, entropy reference and terminal metric occur
throughout. Actual Ricci geometry supplies the analytic solution and
endpoint regularity. The square-root logarithm is proved nonnegative.
The stronger initial-slice scalar variant is retained separately.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The logarithm under the source square root is nonnegative, derived from
actual geometry and the original scalar lower bound. -/
theorem kernel_log_entropy_ratio_nonneg_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {s t : ℝ} (hst : s < t) (hwindow : Icc s t ⊆ J)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (g s) y) (x w : M) :
    0 ≤ Real.log
      (logGradientKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) *
        Real.exp (-pointedNashEntropy g K s t x) /
          ((t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K x t w s)) := by
  let D := RealTimeInterval.closed s t hst.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hrestricted : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier :=
    hflow.mono hwindow
  have hS : IsSolutionOn S :=
    hrestricted.isSolutionOn_of_ordConnected ordConnected_Icc hst (fun _ h => h)
  have hg : MetricFamilyLocallySmoothOn g s t :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hwindow
  exact kernel_log_entropy_ratio_nonneg S hS (hK s t hst hwindow) hg
    (fun _ h => h) (fun _ h => h) le_rfl hst le_rfl hn Rmin hR x w

/-- The intrinsic terminal later-pole gradient satisfies the source estimate
from only an initial-slice scalar lower bound. -/
theorem kernel_gradient_div_le_entropy_normalized_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {s t : ℝ} (hst : s < t) (hwindow : Icc s t ⊆ J)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (g s) y) (x w : M) :
    Real.sqrt (normGradSqFun (g t) (fun y => K y t w s) x) /
        K x t w s ≤
      (2 / Real.sqrt (t - s)) * Real.sqrt (Real.log
        (logGradientKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) *
          Real.exp (-pointedNashEntropy g K s t x) /
            ((t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K x t w s))) := by
  let D := RealTimeInterval.closed s t hst.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hrestricted : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier :=
    hflow.mono hwindow
  have hS : IsSolutionOn S :=
    hrestricted.isSolutionOn_of_ordConnected ordConnected_Icc hst (fun _ h => h)
  have hg : MetricFamilyLocallySmoothOn g s t :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hwindow
  exact kernel_gradient_div_le_entropy_normalized S hS (hK s t hst hwindow) hg
    (fun _ h => h) (fun _ h => h) le_rfl hst le_rfl hn Rmin hR x w

/-- The printed whole-slab scalar variant of Theorem 7.5, with the same
original kernel and entropy reference. -/
theorem kernel_gradient_div_le_entropy_normalized_of_scalar_lower_slab_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {s t : ℝ} (hst : s < t) (hwindow : Icc s t ⊆ J)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ q ∈ Icc s t, ∀ y, Rmin ≤ metricScalarAt (g q) y)
    (x w : M) :
    Real.sqrt (normGradSqFun (g t) (fun y => K y t w s) x) /
        K x t w s ≤
      (2 / Real.sqrt (t - s)) * Real.sqrt (Real.log
        (logGradientKernelBound (Module.finrank ℝ E) (Rmin * (t - s)) *
          Real.exp (-pointedNashEntropy g K s t x) /
            ((t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K x t w s))) := by
  exact kernel_gradient_div_le_entropy_normalized_on hflow hK hst hwindow hn Rmin
    (hR s ⟨le_rfl, hst.le⟩) x w

end RicciFlow.Bamler.Entropy

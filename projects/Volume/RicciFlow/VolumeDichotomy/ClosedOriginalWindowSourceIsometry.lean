/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalOpenLeftFlow
import RicciFlow.Bamler.MetricFlow.SupportFlowIsometry
import RicciFlow.Bamler.MetricFlow.RicciFlowOn

/-! # The original support window and its unchanged ordinary Ricci flow

Every time in the window lies strictly before the original pole. Positivity
of the original kernel therefore gives full support, and its literal support
inclusion is a flow isometry. The ordinary target flow retains the identical
original closed kernel and metric.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]

/-- The original closed kernel remains a kernel on every actual smaller time set. -/
theorem closed_original_kernel_on_subset
    {h : ℝ} (hh : 0 ≤ h) (j : ℕ)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : IsRicciFlowOn g (closedPoleSlab j h hh).carrier)
    {W : Set ℝ} (hW : W ⊆ (closedPoleSlab j h hh).carrier) :
    IsEvolvingHeatKernelOn g W
      (heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth) := by
  intro c d hcd hsub
  exact forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g ordConnected_Icc
    hg.locallySmooth c (hW (hsub ⟨le_rfl, hcd.le⟩)) d
    (hW (hsub ⟨hcd.le, le_rfl⟩)) hcd.le

/-- On a strict-past window the literal original support inclusion is an
isometry of metric flows, not just an isometry of individual time slices. -/
def closed_original_window_supportIsometry
    {h : ℝ} (hh : 0 ≤ h) (j : ℕ)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : IsRicciFlowOn g (closedPoleSlab j h hh).carrier) (p : N)
    {W : Set ℝ} (hW : W ⊆ (closedPoleSlab j h hh).carrier) (hconn : W.OrdConnected)
    (hbefore : ∀ t ∈ W, t < h) :
    let hflow := (closed_original_native_ricciFlow hh j g hg).mono hW
    let hK := closed_original_kernel_on_subset hh j g hg hW
    FlowIsometry ((closedPoleHeatPair hh j g hg p).flow.restrict hW)
      (metricFlowOfRicciFlowOn hconn hflow hK) := by
  intro hflow hK
  let F := evolvingMetricFlowOfSuperRicciFlowOn ordConnected_Icc
    (metricFamilySmoothOn_of_forall_locallySmooth hg.locallySmooth)
    (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth)
    (hg.isSuperRicciFlowOn.mono interior_subset)
  have htop : IsGreatest (closedPoleSlab j h hh).carrier h :=
    isGreatest_Icc (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
  let μ := F.conjugateHeatKernelOfGreatest htop p
  exact ofConjugateHeatFlowSupportFlowIsometry μ hW fun t => by
    rw [ConjugateHeatFlow.support_eq_sliceSupport F μ ⟨t, hW t.2⟩
      ⟨h, htop.1⟩ (hbefore t t.2)]
    exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ ordConnected_Icc _ _ _
      (t := ⟨h, htop.1⟩) (hbefore t t.2)

end RicciFlow.VolumeDichotomy

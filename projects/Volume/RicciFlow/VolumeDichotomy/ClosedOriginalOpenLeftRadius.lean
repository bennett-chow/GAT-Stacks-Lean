/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowParabolicVolume
import RicciFlow.Geometry.RicciFlowSolution
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import RicciFlow.Bamler.Regularity.CurvatureRadius
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel

/-! # The genuine closed flow on an open-left source interval

The metric is unchanged globally. Restricting its admitted time set can only
increase the curvature radius, since its defining time window is intersected
with that set. The original closed heat kernel remains a kernel on every
compact subinterval and agrees with the kernel chosen on the open-left domain.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Analysis.Parabolic
open Bamler Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

/-- Restricting only the admitted times retains every original admissible radius. -/
theorem curvatureRadius_le_of_same_metric_time_subset
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) {D D' : RealTimeInterval}
    (hsub : D'.carrier ⊆ D.carrier) (x : N) (t : ℝ) :
    curvatureRadius (toSolutionOn g D) x t ≤ curvatureRadius (toSolutionOn g D') x t := by
  unfold curvatureRadius parabolicBoundRadius
  refine iSup₂_le fun r hr => ?_
  apply le_iSup_of_le r
  apply le_iSup_of_le (show IsCurvatureRadius (toSolutionOn g D') x t r from ?_)
  · exact le_rfl
  · exact ⟨hr.1, fun s hs hst y hy => hr.2 s (hsub hs) hst y hy⟩

variable [CompactSpace N] [ConnectedSpace N]
  [NeZero (Module.finrank ℝ E)]

omit [CompactSpace N] [ConnectedSpace N] [NeZero (Module.finrank ℝ E)] in
/-- The actual closed metric, on an open-left terminal interval, is still an
honest Ricci solution and its curvature radius dominates the original one. -/
theorem closed_original_openLeft_solution_and_radius
    {h a : ℝ} (hh : 0 ≤ h) (n : ℕ)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : IsRicciFlowOn g (closedPoleSlab n h hh).carrier)
    (hbuf : -((n : ℝ) + 1) ≤ a) (hah : a < h) :
    let D := RealTimeInterval.openClosed a h h ⟨hah, le_rfl⟩
    IsSolutionOn (toSolutionOn g D) ∧
      (∀ t ∈ D.carrier, ∃ s ∈ D.carrier, s < t) ∧
      ∀ (x : N) (t : ℝ), curvatureRadius (toSolutionOn g (closedPoleSlab n h hh)) x t ≤
        curvatureRadius (toSolutionOn g D) x t := by
  intro D
  have hsub : D.carrier ⊆ (closedPoleSlab n h hh).carrier :=
    fun _ ht => ⟨hbuf.trans ht.1.le, ht.2⟩
  have hends : -((n : ℝ) + 1) ≤ h := by linarith
  have hjoint := (hg.locallySmooth _ (left_mem_Icc.mpr hends) _
    (right_mem_Icc.mpr hends) hends).contMDiffOn
  have hsol : IsSolutionOn (toSolutionOn g D) :=
    isSolutionOn_of_joint_metric D (uniqueDiffOn_Ioc a h) g
      (hjoint.mono (prod_mono hsub subset_rfl))
      (fun t ht x v w => (hg.equation t (hsub (D.regular_subset ht)) x v w).mono hsub)
  refine ⟨hsol, ?_, ?_⟩
  · intro t ht
    refine ⟨(a + t) / 2, ?_, ?_⟩
    · exact ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
    · linarith [ht.1]
  · exact fun x t => curvatureRadius_le_of_same_metric_time_subset g hsub x t

/-- The literal original closed kernel is retained on the open-left domain. -/
theorem closed_original_kernel_on_openLeft
    {h a : ℝ} (hh : 0 ≤ h) (n : ℕ)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : IsRicciFlowOn g (closedPoleSlab n h hh).carrier)
    (hbuf : -((n : ℝ) + 1) ≤ a) :
    IsEvolvingHeatKernelOn g (Ioc a h)
      (heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth) := by
  intro c d hcd hsub
  exact forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g ordConnected_Icc
    hg.locallySmooth c ⟨hbuf.trans (hsub ⟨le_rfl, hcd.le⟩).1.le,
      (hsub ⟨le_rfl, hcd.le⟩).2⟩ d
    ⟨hbuf.trans (hsub ⟨hcd.le, le_rfl⟩).1.le, (hsub ⟨hcd.le, le_rfl⟩).2⟩ hcd.le

end RicciFlow.VolumeDichotomy

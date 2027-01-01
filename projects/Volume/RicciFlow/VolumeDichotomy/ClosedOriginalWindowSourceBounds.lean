/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowSourceIsometry
import RicciFlow.VolumeDichotomy.ClosedOriginalOpenLeftChartBounds
import RicciFlow.Bamler.MetricFlow.FlowIsometryRegularChart

/-! # Chart bounds on the actual restricted closed-source support flow

The chart is constructed on the original metric and transported by the literal
support flow isometry. Its point is the given source representative; its radius
and volume floor come from the original curvature radius and Nash entropy.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume Bamler Bamler.MetricFlow Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {n : ℕ} [NeZero n] {N : Type u} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N]
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

/-- Original radius and entropy provide the exact eventual-chart-bounds
interface on the actual support restriction, with no chart or regularity premise. -/
theorem closed_original_window_source_chart_bounds
    {h : ℝ} (hh : 0 ≤ h) (j : ℕ)
    (g : ℝ → SmoothRiemannianMetric (𝓡 n) N)
    (hg : IsRicciFlowOn g (closedPoleSlab j h hh).carrier) (p : N)
    {W : Set ℝ} (hW : W ⊆ (closedPoleSlab j h hh).carrier) (hconn : W.OrdConnected)
    (hleft : ∀ t ∈ W, ∃ s ∈ W, s < t) (hbefore : ∀ t ∈ W, t < h)
    (z : ((closedPoleHeatPair hh j g hg p).flow.restrict hW).SpaceTime)
    {ρ τ Y : ℝ} (hρ : 0 < ρ) (hscale : (ρ / 2) ^ 2 ≤ τ)
    (hslab : Icc ((z.time : ℝ) - τ) z.time ⊆ W)
    (hradius : ENNReal.ofReal ((n : ℝ) * ρ) <
      curvatureRadius (toSolutionOn g (closedPoleSlab j h hh)) z.point.val z.time)
    (hwindow : Icc ((z.time : ℝ) - ρ ^ 2) (z.time + ρ ^ 2) ⊆ W)
    (hN : -Y ≤ pointedNashEntropy g
      (heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth)
      ((z.time : ℝ) - τ) z.time z.point.val) :
    let α := noncollapseVolumeConstant n * Real.exp (-Y) * (ρ / 2) ^ n
    0 < α ∧ ∃ (ψ : ((closedPoleHeatPair hh j g hg p).flow.restrict hW).RegularChart)
      (y : ψ.Carrier) (ht : (z.time : ℝ) ∈ ψ.times),
      ψ.toSpaceTime (y, ⟨_, ht⟩) = z ∧
      (ψ.toChartFlow y z.time).Bounds ρ α ∧
      Icc ((z.time : ℝ) - ρ ^ 2) (z.time + ρ ^ 2) ⊆ ψ.openTimes := by
  intro α
  let D : RealTimeInterval := {
    carrier := W
    regular := interior W
    initial := z.time
    initial_mem := z.time.2
    regular_subset := interior_subset
    regular_isOpen := isOpen_interior
    regular_mem_nhds := fun ht => mem_interior_iff_mem_nhds.mp ht }
  let hflow := (closed_original_native_ricciFlow hh j g hg).mono hW
  let hK := closed_original_kernel_on_subset hh j g hg hW
  let φ := regularChartOfRicciFlowOn hconn hleft hflow hK
  let iso := closed_original_window_supportIsometry hh j g hg p hW hconn hbefore
  let ψ := φ.mapFlowIsometry iso.symm
  have hb := regularChartOfRicciFlowOn_bounds_of_entropy_curvatureRadius (toSolutionOn g D)
    hconn Subset.rfl hleft hflow hK z.point.val hρ hscale hslab
    (hradius.trans_le (curvatureRadius_le_of_same_metric_time_subset g hW z.point.val z.time))
    hwindow hN
  refine ⟨hb.1, ψ, z.point.val, z.time.2, ?_, hb.2.1, ?_⟩
  · change iso.spaceTimeEquiv.symm (iso.spaceTimeEquiv z) = z
    exact iso.spaceTimeEquiv.symm_apply_apply z
  · intro s hs
    exact ⟨hwindow hs, self_mem_nhdsWithin⟩

end RicciFlow.VolumeDichotomy

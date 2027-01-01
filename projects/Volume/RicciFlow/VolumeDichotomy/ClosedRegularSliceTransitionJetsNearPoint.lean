/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSlicePhysicalTransitionJets

/-! # A fixed coordinate neighborhood for a convergent family of physical transitions -/
noncomputable section
open Set Filter Metric DifferentialGeometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.TensorMetric
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N]


/-- If the physical maps converge at moving points and locally pull back the
row metrics, their derivatives of every order converge on a ball about each
point, in the two fixed gauges of the limiting metrics. The radius is chosen
from the overlap and its limiting transition. -/
theorem closedRegularSlice_transition_jets_near_point
    (m : SmoothRiemannianMetric 𝓘(ℝ, E) M) (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (m' : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (g' : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hm : MetricCInfConvergenceOnCompacts m' m m) (hg : MetricCInfConvergenceOnCompacts g' g g)
    (φ : ℕ → M → N) (η : M → N) (cont : Continuous η)
    (row : ∀ᶠ k in atTop, ∃ d : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (φ k),
      localPullMetric (g' k) (φ k) d = m' k)
    (joint : ∀ p, Tendsto (fun v : ℕ × M => φ v.1 v.2) (atTop ×ˢ 𝓝 p) (𝓝 (η p))) (p : M) :
    let x := metricChartEuclideanEquiv m p (extChartAt 𝓘(ℝ, E) p p)
    ∃ r : ℝ, 0 < r ∧ MapCInfConvergenceOnCompacts (ball x r)
      (fun k => euclideanChartExpression m g (φ k) p (η p))
      (euclideanChartExpression m g η p (η p)) := by
  intro x
  let q := η p
  let A := metricChartEuclideanEquiv m p
  let B := metricChartEuclideanEquiv g q
  let c := extChartAt 𝓘(ℝ, E) p
  let b := extChartAt 𝓘(ℝ, E) q
  let y := B (b q)
  let w := c.symm ∘ A.symm
  obtain ⟨r, hr, s, hs, estimate⟩ := closedRegularSlice_physical_isometry_jets_in_limiting_charts
    m g p q
  let V := ball y (s / 2)
  let S : Set N := b.source ∩ ((B ∘ b) ⁻¹' V)
  have near : S ∈ 𝓝 q := inter_mem (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) q)
    ((B.continuousAt.comp (continuousAt_extChartAt q)).preimage_mem_nhds
      (ball_mem_nhds _ (half_pos hs)))
  obtain ⟨J, hJ, P, hP, sub⟩ := Filter.mem_prod_iff.mp ((joint p).eventually_mem near)
  have back : Tendsto w (𝓝 x) (𝓝 p) := by
    have h := (continuousAt_extChartAt_symm' (I := 𝓘(ℝ, E)) (mem_extChartAt_source p)).tendsto
    have hx : A.symm x = c p := A.symm_apply_apply _
    have toChart : Tendsto (fun a => A.symm a) (𝓝 x) (𝓝 (c p)) :=
      hx ▸ A.symm.continuousAt.tendsto
    simpa only [extChartAt_to_inv] using h.comp toChart
  have domain : w ⁻¹' (P ∩ η ⁻¹' S) ∩ ball x r ∈ 𝓝 x :=
    inter_mem (back.eventually_mem (inter_mem hP (cont.continuousAt.preimage_mem_nhds near)))
      (ball_mem_nhds _ hr)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp domain
  let U := ball x (δ / 2)
  have small : closure U ⊆ ball x δ :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hδ))
  have yes (z) (hz : z ∈ U) : w z ∈ P ∧ η (w z) ∈ S := (hd (small (subset_closure hz))).1
  refine ⟨δ / 2, half_pos hδ, estimate U V isOpen_ball isOpen_ball
    ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
    ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
    (small.trans (hd.trans (inter_subset_right.trans ball_subset_closedBall)))
    (closure_ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith : s / 2 ≤ s)))
    m' g' hm hg φ _ ?_ ?_⟩
  · filter_upwards [hJ, row] with k hk hd
    obtain ⟨d, pull⟩ := hd
    have image (z) (hz : z ∈ U) : φ k (w z) ∈ S :=
      @sub (k, w z) ⟨hk, (yes z hz).1⟩
    exact ⟨d, pull, fun z hz => (image z hz).2, fun z hz => (image z hz).1⟩
  · intro z hz
    have lim := (joint (w z)).comp (tendsto_id.prodMk (tendsto_const_nhds (x := w z)))
    exact (B.continuousAt.comp (continuousAt_extChartAt' (yes z hz).2.1)).tendsto.comp lim

end RicciFlow.VolumeDichotomy

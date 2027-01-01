/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.MinJoinProduct
import CheegerColdingNaber.Topology.MetricSpace.L2ProductBox

/-! Actual minimizing segments stay in enlarged source product boxes.
The coarse source buffer is proved before any distortion estimate is used. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff _root_.Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Geometry.Curvature Geometry.Riemannian.Exponential
open Geometry.Riemannian.Geodesic Geometry.Riemannian.CovariantDerivativeAlong
open Geometry.Riemannian.Variation Geometry.Riemannian.NormalCoordinates Integral.Measure

section
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

/-- The actual minimizing segment stays in the original map domain and in the
threefold target box once the distortion is small relative to the squared transverse scale. -/
theorem minJoin_mem_preimage_threefold_product_box
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {Y : Type*} [PseudoMetricSpace Y] (F : M → WithLp 2 (ℝ × Y))
    (o : M) {R ε L r : ℝ} (hR : 0 < R) (hε : 0 ≤ ε)
    (hr : 0 < r) (hrL : r ≤ L) (hsmall : ε < r ^ 2 / (12 * L))
    (W : Set M) (hW : Metric.ball o (3 * R) ⊆ W)
    (hdist : ∀ u ∈ W, ∀ v ∈ W, |dist u v - dist (F u) (F v)| ≤ ε)
    (x y : M) (hxR : x ∈ Metric.ball o R) (hyR : y ∈ Metric.ball o R)
    (a : ℝ) (q : Y)
    (hx : (F x).fst ∈ Ioo (a - L) (a + L) ∧ (F x).snd ∈ Metric.ball q r)
    (hy : (F y).fst ∈ Ioo (a - L) (a + L) ∧ (F y).snd ∈ Metric.ball q r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    minJoin g hEnorm x y t ∈ W ∩ (fun z => WithLp.ofLp (F z)) ⁻¹'
      (Icc (a - 3 * L) (a + 3 * L) ×ˢ Metric.closedBall q (3 * r)) := by
  have hd (u v : M) : riemannianEDist I u v = ENNReal.ofReal (dist u v) := by
    rw [← IsRiemannianManifold.out (I := I) u v, edist_dist]
  have hzW : minJoin g hEnorm x y t ∈ W := by
    apply hW
    have H := DifferentialGeometry.minJoin_mem_ball_three_mul g hEnorm o hR
      (x := x) (y := y) (by
        rw [hd]
        apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg |>.mpr
        simpa only [Metric.mem_ball, dist_comm x o] using hxR) (by
        rw [hd]
        apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg |>.mpr
        simpa only [Metric.mem_ball, dist_comm y o] using hyR) ht
    rw [hd, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg] at H
    simpa only [Metric.mem_ball, dist_comm (minJoin g hEnorm x y t) o] using H
  have hseg : dist x (minJoin g hEnorm x y t) +
      dist (minJoin g hEnorm x y t) y = dist x y := by
    have H := minJoin_edist_add_eq g hEnorm x y ht
    rw [hd, hd, hd, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ENNReal.ofReal_eq_ofReal_iff (add_nonneg dist_nonneg dist_nonneg) dist_nonneg] at H
    exact H
  obtain ⟨hf, hs⟩ := WithLp.prod_mem_threefold_box_of_distortion F W hε hr hrL hsmall
    hdist x (minJoin g hEnorm x y t) y
    (hW (Metric.ball_subset_ball (by linarith) hxR)) hzW
    (hW (Metric.ball_subset_ball (by linarith) hyR)) hseg a q hx hy
  exact ⟨hzW, ⟨hf.1.le, hf.2.le⟩, Metric.ball_subset_closedBall hs⟩
end
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

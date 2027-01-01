/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.GradientSegments
import CheegerColdingNaber.Topology.MetricSpace.L2Product
import CheegerColdingNaber.Geometry.Comparison.SegmentInequality

/-! Exact distance addition and product confinement for actual minimizing segments.
Application: CN15 published (3.109)--(3.112). -/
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
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every point on the canonical minimizing segment realizes exact distance addition. -/
theorem minJoin_edist_add_eq
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (x y : M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    riemannianEDist I x (minJoin g hEnorm x y t) +
      riemannianEDist I (minJoin g hEnorm x y t) y = riemannianEDist I x y := by
  apply le_antisymm _ riemannianEDist_triangle
  have hleft := minJoin_edist_le g hEnorm x y ht.1
  have hright : riemannianEDist I (minJoin g hEnorm x y t) y ≤
      ENNReal.ofReal ((riemannianEDist I x y).toReal * (1 - t)) := by
    have H := intrinsicGeodesic_riemannianEDist_le g hEnorm x
      (minimizingVec g hEnorm x y) (s := t) (t := 1) ht.2
    change riemannianEDist I (minJoin g hEnorm x y t) (minJoin g hEnorm x y 1) ≤ _ at H
    rw [minJoin_one, minimizingVec_len] at H
    exact H
  apply (add_le_add hleft hright).trans_eq
  rw [← ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg ht.1)
    (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr ht.2))]
  rw [show (riemannianEDist I x y).toReal * t +
    (riemannianEDist I x y).toReal * (1 - t) = (riemannianEDist I x y).toReal by ring]
  exact ENNReal.ofReal_toReal (riemannianEDist_ne_top (I := I) x y)

end
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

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

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual minimizing Riemannian segments satisfy the quantitative product-box
confinement estimate on a triple-ball distortion domain. -/
theorem minJoin_image_mem_product_box_of_distortion
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {Y : Type*} [PseudoMetricSpace Y] (F : M → WithLp 2 (ℝ × Y))
    (o : M) {R ε : ℝ} (hR : 0 < R) (hε : 0 ≤ ε)
    (hdist : ∀ u ∈ Metric.ball o (3 * R), ∀ v ∈ Metric.ball o (3 * R),
      |dist u v - dist (F u) (F v)| ≤ ε)
    (x y : M) (hxR : x ∈ Metric.ball o R) (hyR : y ∈ Metric.ball o R)
    (a b r : ℝ) (q : Y)
    (hx : (F x).fst ∈ Ioo a b ∧ (F x).snd ∈ Metric.ball q r)
    (hy : (F y).fst ∈ Ioo a b ∧ (F y).snd ∈ Metric.ball q r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (F (minJoin g hEnorm x y t)).fst ∈
      Ioo (a - Real.sqrt (3 * ε * (2 * dist (F x) (F y) + 3 * ε)) / 2)
        (b + Real.sqrt (3 * ε * (2 * dist (F x) (F y) + 3 * ε)) / 2) ∧
    (F (minJoin g hEnorm x y t)).snd ∈ Metric.ball q
      (2 * r + Real.sqrt (3 * ε * (2 * dist (F x) (F y) + 3 * ε)) / 2) := by
  have hd (u v : M) : riemannianEDist I u v = ENNReal.ofReal (dist u v) := by
    rw [← IsRiemannianManifold.out (I := I) u v, edist_dist]
  have hzR : minJoin g hEnorm x y t ∈ Metric.ball o (3 * R) := by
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
  exact WithLp.prod_mem_box_of_distortion F (Metric.ball o (3 * R)) hε hdist
    x (minJoin g hEnorm x y t) y
    (Metric.ball_subset_ball (by linarith) hxR) hzR
    (Metric.ball_subset_ball (by linarith) hyR) hseg a b r q hx hy
end
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

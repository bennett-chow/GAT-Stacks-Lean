/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.GradientAlongCurve
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Actual distance along a minimizing geodesic is absolutely continuous. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.Geodesic Geometry.Riemannian.Exponential
open Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [MetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] [ConnectedSpace M]

/-- The canonical minimizing geodesic, extended to all real times, is Lipschitz
with its actual endpoint distance as constant. -/
theorem lipschitzWith_minJoin
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (p q : M) :
    LipschitzWith (nndist p q) (minJoin g hEnorm p q) := by
  have hlen : Real.sqrt (g.inner p (minimizingVec g hEnorm p q)
      (minimizingVec g hEnorm p q)) = dist p q := by
    rw [minimizingVec_len, ← IsRiemannianManifold.out (I := I), edist_dist,
      ENNReal.toReal_ofReal dist_nonneg]
  have hbound (s t : ℝ) (hst : s ≤ t) :
      dist (minJoin g hEnorm p q s) (minJoin g hEnorm p q t) ≤ dist p q * (t - s) := by
    have h := intrinsicGeodesic_riemannianEDist_le g hEnorm p
      (minimizingVec g hEnorm p q) hst
    rw [hlen, ← IsRiemannianManifold.out (I := I), edist_dist] at h
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg dist_nonneg (sub_nonneg.mpr hst))).mp h
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rcases le_total s t with hst | hts
  · simpa only [coe_nndist, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr hst), neg_sub] using hbound s t hst
  · simpa only [coe_nndist, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hts), dist_comm] using hbound t s hts

/-- Distance from any fixed point along the canonical minimizing geodesic
satisfies the fundamental theorem of calculus on every finite time interval,
including intervals that meet a cut locus or the fixed point. -/
theorem integral_deriv_distance_minJoin
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (x p q : M) (a b : ℝ) :
    IntervalIntegrable (deriv (fun t => dist x (minJoin g hEnorm p q t))) volume a b ∧
    (∫ t in a..b, deriv (fun s => dist x (minJoin g hEnorm p q s)) t) =
      dist x (minJoin g hEnorm p q b) - dist x (minJoin g hEnorm p q a) := by
  have hL := (LipschitzWith.dist_right x).comp (lipschitzWith_minJoin g hEnorm p q)
  have hA : AbsolutelyContinuousOnInterval (fun t => dist x (minJoin g hEnorm p q t)) a b :=
    hL.lipschitzOnWith.absolutelyContinuousOnInterval
  exact ⟨hA.intervalIntegrable_deriv, hA.integral_deriv_eq_sub⟩
end DifferentialGeometry

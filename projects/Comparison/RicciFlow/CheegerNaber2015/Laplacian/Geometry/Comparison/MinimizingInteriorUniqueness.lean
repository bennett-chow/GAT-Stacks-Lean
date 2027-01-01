/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/

import DifferentialGeometry.Geometry.Comparison.Volume.PolarCoordinates
import DifferentialGeometry.Geometry.Exponential.MinimizingVector

/-! Uniqueness of minimizing vectors at interior minimizing endpoints. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff _root_.Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Geometry.Curvature Geometry.Riemannian.Exponential
open Geometry.Riemannian.Geodesic Geometry.Riemannian.CovariantDerivativeAlong
open Geometry.Riemannian.Variation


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


/-- The library's chosen minimizing vector agrees with the actual interior
minimizing vector, without any condition on the choice at cut-locus points. -/
theorem minimizingVec_exp_eq_of_mem_segmentInt
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) {v : TangentSpace I p} (hv : v ∈ SegmentInt g hEnorm p) :
    minimizingVec g hEnorm p (expMapIntrinsic g hEnorm p v) = v := by
  have hw : minimizingVec g hEnorm p (expMapIntrinsic g hEnorm p v) ∈
      SegmentDom g hEnorm p := by
    rw [mem_segmentDom, minimizingVec_exp]
    exact minimizingVec_len g hEnorm p _
  exact (expMapIntrinsic_eq_of_left_mem_segInt g hEnorm p hv hw
    (minimizingVec_exp g hEnorm p _).symm).symm

/-- The canonical chosen segment agrees with the radial geodesic below the cut locus. -/
theorem minJoin_exp_eq_of_mem_segmentInt
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) {v : TangentSpace I p} (hv : v ∈ SegmentInt g hEnorm p) (t : ℝ) :
    minJoin g hEnorm p (expMapIntrinsic g hEnorm p v) t =
      intrinsicGeodesic g hEnorm p v t := by
  rw [minJoin, minimizingVec_exp_eq_of_mem_segmentInt g hEnorm p hv]
end
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/

import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.JointMinimizing

/-! Reversal of the canonical minimizing segments outside a product-volume null set. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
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


/-- Reversing the canonical minimizing segment gives the canonical segment
in the opposite direction whenever the latter endpoint pair is below the cut locus. -/
theorem minJoin_reverse_of_mem_minimizingPairDomain
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {p q : M} (hpq : (q, p) ∈ minimizingPairDomain g hEnorm) (t : ℝ) :
    minJoin g hEnorm q p t = minJoin g hEnorm p q (1 - t) := by
  let v := minimizingVec g hEnorm p q
  let γ := intrinsicGeodesic g hEnorm p v
  let w : TangentSpace I (γ 1) := -mfderiv 𝓘(ℝ, ℝ) I γ 1 1
  have hγ1 : γ 1 = q := minimizingVec_exp g hEnorm p q
  have hrev (s : ℝ) : intrinsicGeodesic g hEnorm (γ 1) w s = γ (1 - s) := by
    calc
      _ = intrinsicGeodesic g hEnorm (γ 1) (mfderiv 𝓘(ℝ, ℝ) I γ 1 1) (-s) := by
        simpa only [neg_one_smul, neg_one_mul] using
          intrinsicGeo_smul_apply g hEnorm (γ 1)
            (mfderiv 𝓘(ℝ, ℝ) I γ 1 1) (-1) s
      _ = γ (-s + 1) := (congrFun (intrinsicGeodesic_continuation g hEnorm p v 1) (-s)).symm
      _ = _ := by congr 1; ring
  have hexp : expMapIntrinsic g hEnorm (γ 1) w = p := by
    change intrinsicGeodesic g hEnorm (γ 1) w 1 = p
    rw [hrev, sub_self]
    exact intrinsicGeodesic_zero g hEnorm p v
  have hw : w ∈ SegmentDom g hEnorm (γ 1) := by
    rw [mem_segmentDom, hexp]
    have hspeed : g.inner (γ 1) w w = g.inner p v v := by
      simpa only [w, map_neg, neg_apply, neg_neg] using
        intrinsicGeodesic_speedSq_eq g hEnorm p v 1
    rw [hspeed, hγ1, riemannianEDist_comm]
    exact minimizingVec_len g hEnorm p q
  have hpq' : (γ 1, p) ∈ minimizingPairDomain g hEnorm := by rw [hγ1]; exact hpq
  obtain ⟨u, hu, huexp⟩ := hpq'
  have huw : u = w := expMapIntrinsic_eq_of_left_mem_segInt g hEnorm (γ 1) hu hw
    (huexp.trans hexp.symm)
  have hwint : w ∈ SegmentInt g hEnorm (γ 1) := huw ▸ hu
  have hj := minJoin_exp_eq_of_mem_segmentInt g hEnorm (γ 1) hwint t
  rw [hexp, hrev, hγ1] at hj
  exact hj

private local instance borelM : MeasurableSpace M := borel M
private local instance borelSpaceM : BorelSpace M := ⟨rfl⟩

/-- One null set of endpoint pairs suffices for reversal at every real time. -/
theorem ae_minJoin_reverse
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g) :
    ∀ᵐ pq ∂((Integral.Measure.riemannianVolumeMeasure I M g).prod
      (Integral.Measure.riemannianVolumeMeasure I M g)),
      ∀ t : ℝ, minJoin g hEnorm pq.1 pq.2 t = minJoin g hEnorm pq.2 pq.1 (1 - t) := by
  filter_upwards [ae_mem_minimizingPairDomain g hEnorm] with pq hpq
  intro t
  exact minJoin_reverse_of_mem_minimizingPairDomain g hEnorm hpq t

end
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

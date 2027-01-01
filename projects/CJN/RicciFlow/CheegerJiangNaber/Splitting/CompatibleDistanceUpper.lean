/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.DistanceUpper
import RicciFlow.Geometry.Metric.CompletenessCompatibility

/-! The original splitting map's sharp upper distance estimate in any
complete ambient metric compatible with the Riemannian structure. -/

noncomputable section
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian
open Bundle Manifold Set WithLp
open scoped Manifold ContDiff ENNReal
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M] [CompleteSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The original splitting map's sharp upper distance bound in any
complete metric compatible with the given Riemannian structure. -/
theorem IsHarmonicSplittingOnBall.dist_coordinateValue_le_compatible
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm g)
    {k : ℕ} {u : Fin k → M → ℝ} {p : M} {R δ ε : ℝ}
    (h : IsHarmonicSplittingOnBall g u p R δ) (hδε : δ ≤ ε)
    {x y : M} (hx : x ∈ riemannianBallOf g p (R / 2))
    (hy : y ∈ riemannianBallOf g p (R / 2)) :
    dist (coordinateValue u x) (coordinateValue u y) ≤ (1 + ε) * dist x y := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  have hd (z w : M) : @dist M g.toPseudoMetricSpace.toDist z w = dist z w := by
    change (riemannianEDistOf g z w).toReal = dist z w
    rw [riemannianEDistOf_eq_riemannianEDist g hEnorm,
      ← IsRiemannianManifold.out (I := I), edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hb : @Metric.ball M g.toPseudoMetricSpace p (R / 2) = riemannianBallOf g p (R / 2) := by
    ext z
    change @dist M g.toPseudoMetricSpace.toDist z p < R / 2 ↔
      riemannianEDistOf g p z < ENNReal.ofReal (R / 2)
    rw [hd, riemannianEDistOf_eq_riemannianEDist g hEnorm,
      ← IsRiemannianManifold.out (I := I), edist_lt_ofReal, dist_comm]
  have hg := RiemannianMetricComplete.of_compatible_complete_metric g hEnorm
  have hh := h.dist_coordinateValue_le hg hδε x (hb.symm ▸ hx) y (hb.symm ▸ hy)
  rwa [hd] at hh
end CheegerJiangNaber

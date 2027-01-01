/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.NormedThreeCurvatureRank
import RicciFlow.VolumeDichotomy.CenteredFactorRank
import RicciFlow.VolumeDichotomy.RankOneNativeMaximum
import RicciFlow.VolumeDichotomy.FlatLineCurvatureCone
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback

/-! # Detecting the rank of a factor from unframed ambient curvature norms -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E F L H K H' M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {B : ModelWithCorners ℝ L H'}
  [I.Boundaryless] [J.Boundaryless] [B.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]
  [TopologicalSpace P] [ChartedSpace H' P] [IsManifold B ∞ P] [T2Space P]

set_option backward.isDefEq.respectTransparency false in
/-- Genuine product curvature evaluated on four horizontal vectors is the
factor curvature. The product uses its native normed model. -/
theorem sectionalRm_normed_product_horizontal
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (x : M) (y : N) (a b c d : TangentSpace I x) :
    metricRm04StandardAt (g.prod h) (x, y)
      (a, (0 : TangentSpace J y)) (b, 0) (c, 0) (d, 0) =
        metricRm04StandardAt g x a b c d := by
  change metricRm04At (g.prod h) (x,y) (vec4 (I := I.prod J)
    (x := (x,y)) (a,0) (b,0) (c,0) (d,0)) = metricRm04StandardAt g x a b c d
  rw [metricRm04At_productMetric_apply]
  have hfirst : (fun k : Fin 4 => (vec4 (I := I.prod J) (x := (x, y))
      (a, (0 : TangentSpace J y)) (b, 0) (c, 0) (d, 0) k).1) = vec4 (I := I) (x := x) a b c d := by
    ext k
    fin_cases k <;> rfl
  have hsecond : (fun k : Fin 4 => (vec4 (I := I.prod J) (x := (x, y))
      (a, (0 : TangentSpace J y)) (b, 0) (c, 0) (d, 0) k).2) = 0 := by
    ext k
    fin_cases k <;> rfl
  rw [hfirst, hsecond]
  have hz : metricRm04At h y (0 : Fin 4 → TangentSpace J y) = 0 :=
    (metricRm04At h y).map_coord_zero (0 : Fin 4) rfl
  rw [hz, add_zero]
  rfl

omit [B.Boundaryless] in
/-- Horizontal simple bivectors and their finite sums test the entire
curvature operator of the first factor in a local product chart. -/
theorem factor_cone_of_normed_product_chart
    (g : SmoothRiemannianMetric I M) (k : SmoothRiemannianMetric J N)
    (G : SmoothRiemannianMetric B P) (φ : M × N → P) (hφ : IsLocalDiffeomorph (I.prod J) B ∞ φ)
    (hprod : localPullMetric G φ hφ = g.prod k) (q : M × N)
    (hc : metricAlgebraicCurvatureTensorAt G (φ q) ∈ algebraicCurvatureOperatorNonnegativeCone) :
    metricAlgebraicCurvatureTensorAt g q.1 ∈ algebraicCurvatureOperatorNonnegativeCone := by
  rw [mem_algebraicCurvatureOperatorNonnegativeCone] at hc ⊢
  intro n a v w
  let d := mfderiv (I.prod J) B φ q
  have hh := hc n a (fun i => d (v i,0)) (fun i => d (w i,0))
  change 0 ≤ ∑ i, ∑ j, a i * a j * metricRm04StandardAt G (φ q)
    (d (v i,0)) (d (w i,0)) (d (w j,0)) (d (v j,0)) at hh
  change 0 ≤ ∑ i, ∑ j, a i * a j * metricRm04StandardAt g q.1 (v i) (w i) (w j) (v j)
  have he (v w v' w' : TangentSpace I q.1) :
      metricRm04StandardAt G (φ q) (d (v,0)) (d (w,0)) (d (v',0)) (d (w',0)) =
        metricRm04StandardAt g q.1 v w v' w' := by
    exact (metricRm04StandardAt_localPullMetric G φ hφ q (v,0) (w,0) (v',0) (w',0)).symm.trans
      (by rw [hprod]; exact sectionalRm_normed_product_horizontal g k q.1 q.2 v w v' w')
  simpa only [he] using hh

/-- A flat one-dimensional factor contributes neither scalar nor curvature
norm. At positive scalar the other factor has rank one exactly at ambient
points satisfying |Rm| = S. -/
theorem normed_factor_rank_one_iff_ambient_norm
    (g : SmoothRiemannianMetric I M) (k : SmoothRiemannianMetric J N)
    (G : SmoothRiemannianMetric B P) (φ : M × N → P) (hφ : IsLocalDiffeomorph (I.prod J) B ∞ φ)
    (hprod : localPullMetric G φ hφ = g.prod k) (q : M × N)
    (hdim : Module.finrank ℝ E = 3) (hline : Module.finrank ℝ F ≤ 1)
    (hc : metricAlgebraicCurvatureTensorAt G (φ q) ∈ algebraicCurvatureOperatorNonnegativeCone)
    (hpos : 0 < metricScalarAt G (φ q)) :
    nativeMetricCurvatureRank g q.1 = 1 ↔ curvDerivNorm 0 G (φ q) = metricScalarAt G (φ q) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hs : metricScalarAt G (φ q) = metricScalarAt g q.1 := by
    rw [← metricScalarAt_localPull G φ hφ q,hprod,metricScalarAt_productMetric,
      metricScalarAt_eq_zero_of_finrank_le_one k hline,add_zero]
  have hn : curvDerivNorm 0 G (φ q) = Real.sqrt (normSq0S g q.1 4 (metricRm04At g q.1)) := by
    rw [← curvDerivNorm_localPullMetric G φ hφ 0 q,hprod]
    change Real.sqrt (normSq0S (g.prod k) q 4 (metricRm04At (g.prod k) q)) = _
    rw [normSq0S_metricRm04At_productMetric_of_eq_zero g k q
      (metricRm04At_eq_zero_of_finrank_le_one k hline q.2)]
  have hp : 0 < metricScalarAt g q.1 := hs ▸ hpos
  have hiff := curvature_rank_one_iff_normSq_eq_scalar_sq_normed g q.1 hdim
    (factor_cone_of_normed_product_chart g k G φ hφ hprod q hc) hp
  rw [hn,hs]
  exact hiff.trans (Real.sqrt_eq_iff_eq_sq (normSq0S_nonneg g q.1 4 _) hp.le).symm

end RicciFlow.VolumeDichotomy

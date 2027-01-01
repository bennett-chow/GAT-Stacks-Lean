/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RankOneCurvatureNorm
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
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {B : ModelWithCorners ℝ L H'}
  [I.Boundaryless] [J.Boundaryless] [B.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]
  [TopologicalSpace P] [ChartedSpace H' P] [IsManifold B ∞ P] [T2Space P]

omit [B.Boundaryless] in
/-- Horizontal simple bivectors and their finite sums test the entire
curvature operator of the first factor in a local product chart. -/
theorem factor_cone_of_product_chart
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
      (by rw [hprod]; exact sectionalRm_product_horizontal g k q.1 q.2 v w v' w')
  simpa only [he] using hh

/-- A flat one-dimensional factor contributes neither scalar nor curvature
norm. At positive scalar the other factor has rank one exactly at ambient
points satisfying |Rm| = S. -/
theorem factor_rank_one_iff_ambient_norm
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
  have hiff := curvature_rank_one_iff_normSq_eq_scalar_sq g q.1 hdim
    (factor_cone_of_product_chart g k G φ hφ hprod q hc) hp
  rw [hn,hs]
  exact hiff.trans (Real.sqrt_eq_iff_eq_sq (normSq0S_nonneg g q.1 4 _) hp.le).symm

/-- A prescribed rank-one, nonnegative adapted matrix identifies the unframed
curvature norm at the ambient point. The equality can be retained by a new
diagonal even if its line coordinate changes. -/
theorem ambient_curvNorm_eq_scalar_of_adapted_rank_one
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric B P)
    (O : TopologicalSpace.Opens ℝ) (φ : M × O → P)
    (hφ : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) B ∞ φ)
    (hprod : localPullMetric G φ hφ = g.prod ((euclideanMetric (E := ℝ)).restrictOpen O))
    (hdim : Module.finrank ℝ E = 3) (q : M × O) (b : Fin 4 → TangentSpace B (φ q))
    (hON : ∀ i j, G.inner (φ q) (b i) (b j) = if i = j then 1 else 0)
    (hnormal : mfderiv (I.prod 𝓘(ℝ, ℝ)) B φ q (0, 1) = b 0)
    (hpos : 0 < metricScalarAt G (φ q)) {D : Matrix (Fin 3) (Fin 3) ℝ}
    (hm : pointwiseHorizontalHodgeMatrix G (φ q) (fun i => b i.succ) = D)
    (hD : D.PosSemidef) (hr : D.rank = 1) : curvDerivNorm 0 G (φ q) = metricScalarAt G (φ q) := by
  have hs := full_curvature_cone_of_horizontal_matrix g G hdim O φ hφ hprod q b hON hnormal
    (S := 1) zero_lt_one (by simpa only [inv_one,one_smul,hm] using hD)
  apply (factor_rank_one_iff_ambient_norm g _ G φ hφ hprod q hdim (by simp) hs.2 hpos).mp
  exact (horizontalHodge_rank_eq_factor_rank g G hdim O φ hφ hprod q b hON hnormal).symm.trans
    ((congrArg Matrix.rank hm).trans hr)

end RicciFlow.VolumeDichotomy


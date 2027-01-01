/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.DimensionThree.ExteriorRank
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

/-! # Actual three-dimensional curvature rank under a genuine local pullback -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

/-- Curvature rank is transported by the actual differential of a genuine local
diffeomorphism. Both metrics and the Riemann tensor are the actual metric ones. -/
theorem curvature_rank_localPullMetric
    (g : SmoothRiemannianMetric J N) (Φ : M → N) (hΦ : IsLocalDiffeomorph I J ∞ Φ)
    (hdim : Module.finrank ℝ E = 3) (hdim' : Module.finrank ℝ F = 3) (x : M) :
    Module.finrank ℝ (curvatureOperatorImageAt (localPullMetric g Φ hΦ) x
      (metricAlgebraicCurvatureTensorAt (localPullMetric g Φ hΦ) x)) =
    Module.finrank ℝ (curvatureOperatorImageAt g (Φ x)
      (metricAlgebraicCurvatureTensorAt g (Φ x))) := by
  let e := (hΦ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  obtain ⟨b,horth⟩ := exists_orthonormalBasisAt (localPullMetric g Φ hΦ) x hdim
  let b' := b.map e
  have he (v : TangentSpace I x) : e v = mfderiv I J Φ x v := rfl
  have hb (i : Fin 3) : b' i = mfderiv I J Φ x (b i) := by
    change e (b i) = _
    exact he _
  have horth' : OrthonormalBasisAt g (Φ x) b' := by
    intro i j
    rw [hb i,hb j]
    have hh := horth i j
    rw [localPullMetric_inner] at hh
    exact hh
  have hmatrix : curvatureOperatorMatrixAt x b
      (metricAlgebraicCurvatureTensorAt (localPullMetric g Φ hΦ) x) =
      curvatureOperatorMatrixAt (Φ x) b' (metricAlgebraicCurvatureTensorAt g (Φ x)) := by
    ext i j
    change metricRm04StandardAt (localPullMetric g Φ hΦ) x
      (b (bivectorIndex3 i).1) (b (bivectorIndex3 i).2)
      (b (bivectorIndex3 j).2) (b (bivectorIndex3 j).1) =
      metricRm04StandardAt g (Φ x)
      (b' (bivectorIndex3 i).1) (b' (bivectorIndex3 i).2)
      (b' (bivectorIndex3 j).2) (b' (bivectorIndex3 j).1)
    rw [metricRm04StandardAt_localPullMetric,hb,hb,hb,hb]
  calc
    _ = metricCurvatureOperatorRankAt (localPullMetric g Φ hΦ) x hdim :=
      (metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank _ x hdim).symm
    _ = (curvatureOperatorMatrixAt x b
        (metricAlgebraicCurvatureTensorAt (localPullMetric g Φ hΦ) x)).rank :=
      metricCurvatureOperatorRankAt_eq_matrix_rank_of_orthonormal _ x hdim b horth
    _ = (curvatureOperatorMatrixAt (Φ x) b'
        (metricAlgebraicCurvatureTensorAt g (Φ x))).rank := congrArg Matrix.rank hmatrix
    _ = metricCurvatureOperatorRankAt g (Φ x) hdim' :=
      (metricCurvatureOperatorRankAt_eq_matrix_rank_of_orthonormal _ (Φ x) hdim' b' horth').symm
    _ = _ := metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank _ (Φ x) hdim'

end RicciFlow.VolumeDichotomy

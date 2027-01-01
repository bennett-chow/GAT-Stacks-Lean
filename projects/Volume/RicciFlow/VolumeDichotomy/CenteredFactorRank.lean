/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CenteredLineSectionalSign
import DifferentialGeometry.Geometry.Curvature.DimensionThree.ExteriorRank

/-! # Exact curvature rank on the centered three-dimensional factor -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Analysis.Convex DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- Rank of the ambient horizontal Hodge matrix in an adapted orthonormal
frame equals the dimension of the image of the three-factor curvature operator. -/
theorem horizontalHodge_rank_eq_factor_rank
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} [I.Boundaryless] [J.Boundaryless]
    {N M : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
    [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I N) (G : SmoothRiemannianMetric J M)
    (hdim : Module.finrank ℝ E = 3) (O : TopologicalSpace.Opens ℝ)
    (φ : N × O → M) (hφ : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J ∞ φ)
    (hprod : localPullMetric G φ hφ = g.prod ((euclideanMetric (E := ℝ)).restrictOpen O))
    (q : N × O) (b : Fin 4 → TangentSpace J (φ q))
    (hON : ∀ i j, G.inner (φ q) (b i) (b j) = if i = j then 1 else 0)
    (hnormal : mfderiv (I.prod 𝓘(ℝ, ℝ)) J φ q (0, 1) = b 0) :
    (pointwiseHorizontalHodgeMatrix G (φ q) (fun i => b i.succ)).rank =
      Module.finrank ℝ
        (curvatureOperatorImageAt g q.1 (metricAlgebraicCurvatureTensorAt g q.1)) := by
  obtain ⟨C,hC,hpush⟩ := exists_horizontal_factor_basis_of_adapted_frame g G hdim O φ hφ
    hprod q b hON hnormal
  have hm := pointwiseHorizontalHodgeMatrix_localPullMetric G φ hφ q
    (fun i => (C i, (0 : ℝ)))
  simp only [hpush] at hm
  rw [← hm,hprod,pointwiseHorizontalHodgeMatrix_product_horizontal,
    pointwiseHorizontalHodgeMatrix_eq_signed_conjugate]
  refine Eq.trans ?_ ((metricCurvatureOperatorRankAt_eq_matrix_rank_of_orthonormal
    g q.1 hdim C hC).symm.trans (metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank
      g q.1 hdim))
  have hd : horizontalHodgeOrderChange.det ≠ 0 := by
    intro h
    have he := congrArg Matrix.det horizontalHodgeOrderChange_orthogonal
    simp [Matrix.det_mul,h] at he
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hd,Matrix.rank_mul_eq_right_of_det_ne_zero]
  simpa using hd

end RicciFlow.VolumeDichotomy

/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.FunctionalAnalysis.HilbertBasisMultiplierBounds
import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.TimeDerivative
import RicciFlow.Analysis.Elliptic.DirichletResolventIdentities
import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletHeatSemigroup

/-!
# Uniform resolvent differences of Dirichlet heat evolution

The actual spectral multiplier bounds the regularized generator of the compact
Dirichlet heat operator by `1 / (exp 1 * t)`, uniformly in the positive resolvent
parameter. This bound will survive strong domain exhaustion.
-/
noncomputable section
open Manifold MeasureTheory Filter Set
open scoped Topology Manifold ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
section CompactDomain
variable {n : ℕ} [NeZero n] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ N] [T2Space N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
variable (q : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) N)

theorem dirichletResolventHeatDerivative_norm_le
    (σ : ℝ) (hσ : 0 < σ) (t : ℝ) (ht : 0 < t) :
    ‖σ⁻¹ • (weightedResolventDirichletL2 q σ hσ * dirichletHeatSemigroup q t -
      dirichletHeatSemigroup q t)‖ ≤ 1 / (Real.exp 1 * t) := by
  let b := dirichletLaplacianHilbertBasis q
  let lam := dirichletLaplacianEigenvalue (g := q)
  let R := weightedResolventDirichletL2 q σ hσ
  have hR (i : DirichletLaplacianEigenIndex q) : R (b i) = (1 + σ * lam i)⁻¹ • b i := by
    have h := weightedResolventDirichletL2_eigenvector q σ hσ
      (dirichletLaplacianEigenvector q i) (lam i) (dirichletLaplacianEigenvalue_nonneg i)
      (by rw [dirichletLaplacian_dirichletLaplacianEigenvector,
        H1ComplDirichletToLp_dirichletLaplacianEigenvector])
    simpa only [H1ComplDirichletToLp_dirichletLaplacianEigenvector] using h
  apply b.opNorm_le_of_diagonal _ (fun i => -(lam i * Real.exp (-(lam i) * t)) /
    (1 + σ * lam i)) (1 / (Real.exp 1 * t)) (by positivity)
  · intro i
    change σ⁻¹ • (R (dirichletHeatSemigroup q t (b i)) -
      dirichletHeatSemigroup q t (b i)) = _
    rw [dirichletHeatSemigroup_apply, abstractSpectralSemigroup_apply_basis _ _ ht.le,
      heatCoeff_def, map_smul, hR, smul_smul, ← sub_smul, smul_smul]
    congr 1
    have hl : 0 ≤ lam i := dirichletLaplacianEigenvalue_nonneg i
    have hd : (1 + σ * lam i) ≠ 0 := ne_of_gt (by positivity)
    change σ⁻¹ * (Real.exp (-(lam i) * t) * (1 + σ * lam i)⁻¹ -
      Real.exp (-(lam i) * t)) = -(lam i * Real.exp (-(lam i) * t)) / (1 + σ * lam i)
    field_simp [hσ.ne', hd]
    ring
  · intro i
    have hl : 0 ≤ lam i := dirichletLaplacianEigenvalue_nonneg i
    have hd : 0 < 1 + σ * lam i := by positivity
    rw [abs_div, abs_neg, abs_of_nonneg (mul_nonneg hl (Real.exp_pos _).le), abs_of_pos hd]
    exact (div_le_self (mul_nonneg hl (Real.exp_pos _).le) (by nlinarith)).trans
      (expFactorDeriv_le ht)
end CompactDomain
end DifferentialGeometry.Analysis.Parabolic.Dirichlet

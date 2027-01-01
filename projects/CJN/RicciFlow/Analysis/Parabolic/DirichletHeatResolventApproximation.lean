/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletWeightedResolvent
import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletHeatSemigroup
import RicciFlow.Analysis.InnerProductSpace.HilbertBasisConvergence
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Resolvent approximation of the Dirichlet heat semigroup

The variational resolvent has the expected spectral multiplier. Its repeated
steps converge strongly in L² to the pinned spectral semigroup; uniform
contraction bounds extend scalar convergence on eigenvectors to all data.
-/

noncomputable section
open Set Filter Topology

open Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Integral.Measure
open Laplacian.WithBoundary.Dirichlet
variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure (modelWithCornersEuclideanHalfSpace n) M g)

private theorem weightedResolvent_basis (τ : ℝ) (hτ : 0 < τ)
    (i : DirichletLaplacianEigenIndex g) :
    weightedResolventDirichletL2 g τ hτ (dirichletLaplacianHilbertBasis g i) =
      (1 + τ * dirichletLaplacianEigenvalue i)⁻¹ • dirichletLaplacianHilbertBasis g i := by
  have h := congrArg (H1ComplDirichletToLp g)
    (weightedResolventDirichlet_oneSub_smul_dirichletLaplacian g τ hτ
      (dirichletLaplacianEigenvector g i))
  rw [H1ComplDirichletToLp_dirichletLaplacianEigenvector,
    dirichletLaplacian_dirichletLaplacianEigenvector] at h
  change weightedResolventDirichletL2 g τ hτ
    (dirichletLaplacianHilbertBasis g i - τ •
      (-(dirichletLaplacianEigenvalue i) • dirichletLaplacianHilbertBasis g i)) =
        dirichletLaplacianHilbertBasis g i at h
  have halg : dirichletLaplacianHilbertBasis g i - τ •
      (-(dirichletLaplacianEigenvalue i) • dirichletLaplacianHilbertBasis g i) =
      (1 + τ * dirichletLaplacianEigenvalue i) • dirichletLaplacianHilbertBasis g i := by module
  rw [halg, map_smul] at h
  have hc : 1 + τ * dirichletLaplacianEigenvalue i ≠ 0 := by
    have hlam := dirichletLaplacianEigenvalue_nonneg i
    positivity
  calc
    _ = (1 + τ * dirichletLaplacianEigenvalue i)⁻¹ •
        ((1 + τ * dirichletLaplacianEigenvalue i) •
          weightedResolventDirichletL2 g τ hτ (dirichletLaplacianHilbertBasis g i)) := by
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = _ := by rw [h]

private theorem weightedResolvent_pow_basis (τ : ℝ) (hτ : 0 < τ)
    (i : DirichletLaplacianEigenIndex g) (k : ℕ) :
    (weightedResolventDirichletL2 g τ hτ ^ k) (dirichletLaplacianHilbertBasis g i) =
      ((1 + τ * dirichletLaplacianEigenvalue i)⁻¹ ^ k) • dirichletLaplacianHilbertBasis g i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, weightedResolvent_basis,
      smul_smul, pow_succ]

/-- Repeated implicit Euler steps for Dirichlet heat evolution over time `t`. -/
def dirichletHeatBackwardEuler (t : ℝ) (ht : 0 < t) (j : ℕ) : L2 →L[ℝ] L2 :=
  weightedResolventDirichletL2 g (t / ((j : ℝ) + 1)) (by positivity) ^ (j + 1)

private theorem backwardEuler_norm_le (t : ℝ) (ht : 0 < t) (j : ℕ) :
    ‖dirichletHeatBackwardEuler g t ht j‖ ≤ 1 := by
  apply (norm_pow_le' _ (Nat.succ_pos j)).trans
  exact pow_le_one₀ (norm_nonneg _)
    (norm_weightedResolventDirichletL2_le_one g _ (by positivity))

private theorem backwardEulerCoeff_tendsto (t lam : ℝ) :
    Tendsto (fun j : ℕ => ((1 + t / ((j : ℝ) + 1) * lam)⁻¹) ^ (j + 1)) atTop
      (𝓝 (Real.exp (-lam * t))) := by
  have hpow : Tendsto (fun j : ℕ => (1 + (t * lam) / ((j + 1 : ℕ) : ℝ)) ^ (j + 1))
      atTop (𝓝 (Real.exp (t * lam))) :=
    (tendsto_add_atTop_iff_nat 1).mpr (Real.tendsto_one_add_div_pow_exp (t * lam))
  have hinv := hpow.inv₀ (Real.exp_ne_zero (t * lam))
  convert hinv using 1
  · funext j
    simp only [Nat.cast_add, Nat.cast_one, inv_pow, div_mul_eq_mul_div]
  · rw [← Real.exp_neg]
    congr 2
    ring

/-- Repeated variational resolvent steps converge to the original spectral heat semigroup. -/
theorem tendsto_dirichletHeatBackwardEuler (t : ℝ) (ht : 0 < t) (u : L2) :
    Tendsto (fun j => dirichletHeatBackwardEuler g t ht j u) atTop
      (𝓝 (dirichletHeatSemigroup g t u)) := by
  apply HilbertBasis.tendsto_of_uniform_bound
    (dirichletLaplacianHilbertBasis g) (dirichletHeatBackwardEuler g t ht)
    (dirichletHeatSemigroup g t) 1 (backwardEuler_norm_le g t ht) _ u
  intro i
  have hlim := (backwardEulerCoeff_tendsto t (dirichletLaplacianEigenvalue i)).smul_const
    (dirichletLaplacianHilbertBasis g i)
  simpa only [dirichletHeatBackwardEuler, weightedResolvent_pow_basis, dirichletHeatSemigroup_apply,
    abstractSpectralSemigroup_apply_basis _ _ ht.le, heatCoeff_def] using hlim

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

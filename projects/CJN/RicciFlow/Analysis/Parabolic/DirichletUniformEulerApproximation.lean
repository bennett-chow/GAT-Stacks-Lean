/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.FunctionalAnalysis.HilbertBasisMultiplierBounds
import RicciFlow.Analysis.Elliptic.DirichletResolventIdentities
import RicciFlow.Analysis.SpecialFunctions.DyadicEulerApproximation
import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletHeatSemigroup

/-!
# Uniform operator norm approximation of Dirichlet heat evolution

Dyadic implicit Euler powers of the actual variational Dirichlet resolvent
converge in operator norm to the actual spectral heat operator, uniformly over
positive times. The scalar error bound is independent of the compact domain.
-/

noncomputable section
open Manifold MeasureTheory Filter Set
open scoped Topology
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure (modelWithCornersEuclideanHalfSpace n) M g)

/-- A scalar uniform multiplier error bounds the actual Dirichlet Euler operator error. -/
theorem dirichlet_dyadicEuler_bound (j : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hcoeff : ∀ x : ℝ, 0 ≤ x → |Real.exp (-x) - Real.dyadicEulerCoeff j x| ≤ ε)
    (t : ℝ) (ht : 0 < t) :
    ‖dirichletHeatSemigroup g t -
      weightedResolventDirichletL2 g (t / (2 : ℝ) ^ j) (by positivity) ^ (2 ^ j)‖ ≤ ε := by
  let b := dirichletLaplacianHilbertBasis g
  let lam := dirichletLaplacianEigenvalue (g := g)
  let R := weightedResolventDirichletL2 g (t / (2 : ℝ) ^ j) (by positivity)
  have hR (i : DirichletLaplacianEigenIndex g) : R (b i) =
      (1 + (t / (2 : ℝ) ^ j) * lam i)⁻¹ • b i := by
    have h := weightedResolventDirichletL2_eigenvector g (t / (2 : ℝ) ^ j) (by positivity)
      (dirichletLaplacianEigenvector g i) (lam i) (dirichletLaplacianEigenvalue_nonneg i)
      (by rw [dirichletLaplacian_dirichletLaplacianEigenvector,
        H1ComplDirichletToLp_dirichletLaplacianEigenvector])
    simpa only [H1ComplDirichletToLp_dirichletLaplacianEigenvector] using h
  have hpow (k : ℕ) (i : DirichletLaplacianEigenIndex g) : (R ^ k) (b i) =
      (1 + (t / (2 : ℝ) ^ j) * lam i)⁻¹ ^ k • b i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hR, smul_smul, pow_succ]
  apply b.opNorm_le_of_diagonal _
    (fun i => Real.exp (-(lam i) * t) - Real.dyadicEulerCoeff j (t * lam i)) ε hε
  · intro i
    rw [sub_apply, hpow]
    rw [dirichletHeatSemigroup_apply, abstractSpectralSemigroup_apply_basis _ _ ht.le,
      heatCoeff_def]
    change Real.exp (-(lam i) * t) • b i -
      (1 + (t / (2 : ℝ) ^ j) * lam i)⁻¹ ^ (2 ^ j) • b i = _
    rw [← sub_smul]
    congr 2
    simp only [Real.dyadicEulerCoeff, div_mul_eq_mul_div]
  · intro i
    have h := hcoeff (t * lam i) (mul_nonneg ht.le (dirichletLaplacianEigenvalue_nonneg i))
    simpa only [neg_mul, mul_comm t (lam i), mul_neg] using h

/-- Dyadic variational Euler powers converge in operator norm uniformly over positive times. -/
theorem tendstoUniformlyOn_dirichlet_dyadicEuler :
    TendstoUniformlyOn
      (fun j t => if ht : 0 < t then
        weightedResolventDirichletL2 g (t / (2 : ℝ) ^ j) (by positivity) ^ (2 ^ j) else 0)
      (fun t => dirichletHeatSemigroup g t) atTop (Ioi 0) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp Real.tendstoUniformlyOn_dyadicEulerCoeff)
    (ε / 2) (by positivity)] with j hj
  intro t ht
  change 0 < t at ht
  rw [dite_eq_left ht, dist_eq_norm]
  have h := dirichlet_dyadicEuler_bound g j (ε / 2) (by positivity)
    (fun x hx => (by simpa only [Real.dist_eq] using (hj x hx).le)) t ht
  exact h.trans_lt (by linarith)
end DifferentialGeometry.Analysis.Parabolic.Dirichlet

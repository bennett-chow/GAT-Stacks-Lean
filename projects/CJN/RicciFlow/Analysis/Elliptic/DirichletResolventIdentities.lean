/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletWeightedResolvent
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Algebraic identities for the actual Dirichlet resolvent

The variational equation gives symmetry and a quadratic contraction estimate.
The inverse identities for the variational Laplacian give the resolvent identity,
commutation, and the scalar action on every nonnegative-eigenvalue eigenvector.
-/

noncomputable section
open Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Integral.Measure
variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure (modelWithCornersEuclideanHalfSpace n) M g)

private theorem dirichletResolventBilin_symm (τ : ℝ) (u v : H1ComplDirichlet g) :
    dirichletResolventBilin g τ u v = dirichletResolventBilin g τ v u := by
  simp only [dirichletResolventBilin_apply]
  rw [real_inner_comm u v, real_inner_comm (H1ComplDirichletToLp g u) (H1ComplDirichletToLp g v)]

/-- The actual Dirichlet resolvent is symmetric in the L² pairing. -/
theorem weightedResolventDirichletL2_inner (τ : ℝ) (hτ : 0 < τ) (f k : L2) :
    inner ℝ (weightedResolventDirichletL2 g τ hτ f) k =
      inner ℝ f (weightedResolventDirichletL2 g τ hτ k) := by
  let u := weightedResolventDirichlet g τ hτ f
  let v := weightedResolventDirichlet g τ hτ k
  have hu := weightedResolventDirichlet_bilin_eq g τ hτ f v
  have hv := weightedResolventDirichlet_bilin_eq g τ hτ k u
  rw [dirichletResolventBilin_symm] at hu
  change inner ℝ (H1ComplDirichletToLp g u) k = inner ℝ f (H1ComplDirichletToLp g v)
  rw [← hv, hu, real_inner_comm]

/-- The squared L² norm of the solution is controlled by its forcing pairing. -/
theorem weightedResolventDirichletL2_quadratic (τ : ℝ) (hτ : 0 < τ) (f : L2) :
    ‖weightedResolventDirichletL2 g τ hτ f‖ ^ 2 ≤
      inner ℝ (weightedResolventDirichletL2 g τ hτ f) f := by
  have h := norm_H1ComplDirichletToLp_sq_le_dirichletResolventBilin g hτ.le
    (weightedResolventDirichlet g τ hτ f)
  rw [weightedResolventDirichlet_bilin_eq] at h
  exact h

/-- The resolvent identity in the normalization `(1 - τ Δ)⁻¹`. -/
theorem weightedResolventDirichletL2_resolventIdentity
    (τ : ℝ) (hτ : 0 < τ) (σ : ℝ) (hσ : 0 < σ) :
    τ • weightedResolventDirichletL2 g τ hτ - σ • weightedResolventDirichletL2 g σ hσ =
      (τ - σ) • (weightedResolventDirichletL2 g τ hτ).comp
        (weightedResolventDirichletL2 g σ hσ) := by
  apply ContinuousLinearMap.ext
  intro f
  let A := H1ComplDirichletToLp g
  let R := weightedResolventDirichletL2 g τ hτ
  let S := weightedResolventDirichletL2 g σ hσ
  let u : dirichletLaplacianDomain g :=
    ⟨weightedResolventDirichlet g σ hσ f,
      weightedResolventDirichlet_mem_dirichletLaplacianDomain g σ hσ f⟩
  have h₁ := congrArg R (smul_dirichletLaplacian_weightedResolventDirichlet g σ hσ f)
  change R (σ • dirichletLaplacian g u) = R (S f - f) at h₁
  rw [map_smul, map_sub] at h₁
  have h₂ := congrArg A (weightedResolventDirichlet_oneSub_smul_dirichletLaplacian g τ hτ u)
  change R (S f - τ • dirichletLaplacian g u) = S f at h₂
  rw [map_sub, map_smul] at h₂
  change τ • R f - σ • S f = (τ - σ) • R (S f)
  calc
    _ = τ • R f - σ • (R (S f) - τ • R (dirichletLaplacian g u)) := by rw [h₂]
    _ = (τ - σ) • R (S f) +
        τ • (σ • R (dirichletLaplacian g u) - (R (S f) - R f)) := by module
    _ = _ := by rw [h₁, sub_self, smul_zero, add_zero]

/-- Dirichlet resolvents at different positive parameters commute. -/
theorem weightedResolventDirichletL2_commute
    (τ : ℝ) (hτ : 0 < τ) (σ : ℝ) (hσ : 0 < σ) :
    Commute (weightedResolventDirichletL2 g τ hτ) (weightedResolventDirichletL2 g σ hσ) := by
  by_cases heq : τ = σ
  · subst σ
    exact Commute.refl _
  let R := weightedResolventDirichletL2 g τ hτ
  let S := weightedResolventDirichletL2 g σ hσ
  have h₁ := weightedResolventDirichletL2_resolventIdentity g τ hτ σ hσ
  have h₂ := weightedResolventDirichletL2_resolventIdentity g σ hσ τ hτ
  change τ • R - σ • S = (τ - σ) • (R * S) at h₁
  change σ • S - τ • R = (σ - τ) • (S * R) at h₂
  have he : (τ - σ) • (R * S) = (τ - σ) • (S * R) := by
    calc
      _ = τ • R - σ • S := h₁.symm
      _ = -(σ • S - τ • R) := by abel
      _ = -((σ - τ) • (S * R)) := congrArg Neg.neg h₂
      _ = _ := by module
  exact smul_right_injective _ (sub_ne_zero.mpr heq) he

/-- A nonnegative Laplacian eigenvalue gives the expected scalar resolvent multiplier. -/
theorem weightedResolventDirichletL2_eigenvector
    (τ : ℝ) (hτ : 0 < τ) (u : dirichletLaplacianDomain g) (lam : ℝ) (hlam : 0 ≤ lam)
    (heig : dirichletLaplacian g u = -lam • H1ComplDirichletToLp g u) :
    weightedResolventDirichletL2 g τ hτ (H1ComplDirichletToLp g u) =
      (1 + τ * lam)⁻¹ • H1ComplDirichletToLp g u := by
  let A := H1ComplDirichletToLp g
  let R := weightedResolventDirichletL2 g τ hτ
  have h := congrArg A (weightedResolventDirichlet_oneSub_smul_dirichletLaplacian g τ hτ u)
  change R (A u - τ • dirichletLaplacian g u) = A u at h
  rw [heig] at h
  have halg : A u - τ • (-lam • A u) = (1 + τ * lam) • A u := by module
  rw [halg, map_smul] at h
  have hc : 1 + τ * lam ≠ 0 := by positivity
  change R (A u) = (1 + τ * lam)⁻¹ • A u
  calc
    _ = (1 + τ * lam)⁻¹ • ((1 + τ * lam) • R (A u)) := by
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = _ := by rw [h]

/-- The Dirichlet resolvent is a self-adjoint bounded operator on L². -/
theorem weightedResolventDirichletL2_isSelfAdjoint (τ : ℝ) (hτ : 0 < τ) :
    IsSelfAdjoint (weightedResolventDirichletL2 g τ hτ) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (weightedResolventDirichletL2_inner g τ hτ)

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

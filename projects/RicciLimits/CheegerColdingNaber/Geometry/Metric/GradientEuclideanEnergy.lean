/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.GradientEuclideanChain
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! Actual gradient energies of smooth Euclidean-coordinate compositions. -/
noncomputable section
namespace DifferentialGeometry
open Bundle Manifold Geometry.Operator
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual pairing of two coordinate compositions is the bilinear form
of the source Gram matrix applied to their ordinary Euclidean derivatives. -/
theorem inner_gradFun_euclidean_compositions_eq_sum
    (g : SmoothRiemannianMetric I M) {k : ℕ}
    (q : M → EuclideanSpace ℝ (Fin k)) {x : M}
    (hq : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) q x)
    {ψ φ : EuclideanSpace ℝ (Fin k) → ℝ}
    (hψ : DifferentiableAt ℝ ψ (q x)) (hφ : DifferentiableAt ℝ φ (q x)) :
    g.inner x (gradFun g (ψ ∘ q) x) (gradFun g (φ ∘ q) x) =
      ∑ α, ∑ β, fderiv ℝ ψ (q x) (EuclideanSpace.single α 1) *
        fderiv ℝ φ (q x) (EuclideanSpace.single β 1) *
          g.inner x (gradFun g (fun y => q y α) x) (gradFun g (fun y => q y β) x) := by
  classical
  rw [inner_gradFun_comp_euclidean_eq_sum g (ψ ∘ q) q hq hφ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro β _
  rw [g.symm x (gradFun g (ψ ∘ q) x),
    inner_gradFun_comp_euclidean_eq_sum g (fun y => q y β) q hq hψ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [g.symm x (gradFun g (fun y => q y β) x)]
  ring

/-- The actual squared gradient norm of a coordinate composition is the
quadratic form of its Euclidean derivative against the actual source Gram matrix. -/
theorem normGradSqFun_comp_euclidean_eq_sum
    (g : SmoothRiemannianMetric I M) {k : ℕ}
    (q : M → EuclideanSpace ℝ (Fin k)) {x : M}
    (hq : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) q x)
    {ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hψ : DifferentiableAt ℝ ψ (q x)) :
    normGradSqFun g (ψ ∘ q) x =
      ∑ α, ∑ β, fderiv ℝ ψ (q x) (EuclideanSpace.single α 1) *
        fderiv ℝ ψ (q x) (EuclideanSpace.single β 1) *
          g.inner x (gradFun g (fun y => q y α) x) (gradFun g (fun y => q y β) x) := by
  exact inner_gradFun_euclidean_compositions_eq_sum g q hq hψ hψ
end DifferentialGeometry

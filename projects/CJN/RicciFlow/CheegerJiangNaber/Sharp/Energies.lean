/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Operator.CorrectedJetEnergy
import RicciFlow.CheegerJiangNaber.Entropy.Dissipation

/-! The exact nonnegative energies in Theorem 6.3 and Proposition 6.4. -/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Tensor0SBundle
  Geometry.Riemannian.BonnetMyers
open RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The sharp Poisson energy has tensor defect `Hess h - 2g`, not `Hess h`. -/
def sharpPoissonEnergy (g : SmoothRiemannianMetric I M) (n : ℕ) (δ : ℝ)
    (h : M → ℝ) (y : M) : ℝ :=
  correctedJetEnergy g (((n : ℝ) - 1) * δ ^ 2) y
    (hessTensorAt g h y - (2 : ℝ) • metricTensor0S g y) (gradFun g h y)

/-- The sharp energy of one scalar function, with no Hessian offset. -/
def sharpScalarEnergy (g : SmoothRiemannianMetric I M) (n : ℕ) (δ : ℝ)
    (u : M → ℝ) (y : M) : ℝ :=
  correctedJetEnergy g (((n : ℝ) - 1) * δ ^ 2) y
    (hessTensorAt g u y) (gradFun g u y)

/-- The map energy sums the Hessian, Ricci and corrected gradient contributions
over every coordinate. This differs from the operator norm of the differential. -/
def sharpSplittingEnergy (g : SmoothRiemannianMetric I M) (n : ℕ) (δ : ℝ)
    {k : ℕ} (u : Fin k → M → ℝ) (y : M) : ℝ :=
  ∑ a, sharpScalarEnergy g n δ (u a) y

/-- The Poisson energy is nonnegative under the printed Ricci lower bound. -/
theorem sharpPoissonEnergy_nonneg (g : SmoothRiemannianMetric I M)
    {n : ℕ} (hn : 1 ≤ n) (δ : ℝ)
    (hRic : RicciBoundedBelow g (-((n : ℝ) - 1) * δ ^ 2)) (h : M → ℝ) (y : M) :
    0 ≤ sharpPoissonEnergy g n δ h y := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hκ : 0 ≤ ((n : ℝ) - 1) * δ ^ 2 := mul_nonneg (sub_nonneg.mpr hn') (sq_nonneg δ)
  exact (normSq0S_nonneg g y 2 _).trans (normSq_le_correctedJetEnergy g hκ
    (by simpa only [neg_mul] using hRic) y _ _)

/-- The sharp map energy dominates the sum of all coordinate Hessian energies. -/
theorem hessianEnergy_le_sharpSplittingEnergy (g : SmoothRiemannianMetric I M)
    {n : ℕ} (hn : 1 ≤ n) (δ : ℝ)
    (hRic : RicciBoundedBelow g (-((n : ℝ) - 1) * δ ^ 2))
    {k : ℕ} (u : Fin k → M → ℝ) (y : M) :
    (∑ a, normSq0S g y 2 (hessTensorAt g (u a) y)) ≤ sharpSplittingEnergy g n δ u y := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hκ : 0 ≤ ((n : ℝ) - 1) * δ ^ 2 := mul_nonneg (sub_nonneg.mpr hn') (sq_nonneg δ)
  exact Finset.sum_le_sum (fun a _ => normSq_le_correctedJetEnergy g hκ
    (by simpa only [neg_mul] using hRic) y _ _)

end CheegerJiangNaber

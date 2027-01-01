/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.PreliminaryContract
import RicciFlow.CheegerJiangNaber.Transformation.CoordinateAction

/-! Intrinsic Gram identities and uniqueness supplied by the normalized families themselves. -/

noncomputable section
open Manifold Matrix
open scoped Manifold ContDiff Matrix.Norms.Operator
namespace CheegerJiangNaber
open DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The normalized transformed splitting itself supplies the integrability
needed to recover the original Gram form. No larger smoothness buffer is needed. -/
theorem PositiveNormalizedSplittingFamily.gram_eq_inverse_gram
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {p : M} {ρ ε R : ℝ} (F : PositiveNormalizedSplittingFamily g u p ρ ε)
    (hρR : ρ ≤ R) (hR : R ≤ 1) :
    averagedGradientGram g u p R = (F.matrix R)⁻¹ * ((F.matrix R)⁻¹)ᵀ := by
  have hh := (F.splitting R hρR hR).averagedGradientGram_transform (F.matrix R)⁻¹
  rw [← transformCoordinates_mul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (F.det_pos hρR hR).ne'),
    transformCoordinates_one, F.normalized R hρR hR, mul_one] at hh
  exact hh

/-- Every valid family matrix normalizes the actual original Gram form,
without an additional original-map splitting or background-buffer hypothesis. -/
theorem PositiveNormalizedSplittingFamily.normalizes_original_gram
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {p : M} {ρ ε R : ℝ} (F : PositiveNormalizedSplittingFamily g u p ρ ε)
    (hρR : ρ ≤ R) (hR : R ≤ 1) :
    F.matrix R * averagedGradientGram g u p R * (F.matrix R)ᵀ = 1 := by
  rw [F.gram_eq_inverse_gram hρR hR]
  have hi : F.matrix R * (F.matrix R)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (F.det_pos hρR hR).ne')
  calc
    _ = (F.matrix R * (F.matrix R)⁻¹) * (F.matrix R * (F.matrix R)⁻¹)ᵀ := by
      rw [Matrix.transpose_mul]
      simp only [mul_assoc]
    _ = 1 := by rw [hi, Matrix.transpose_one, mul_one]

/-- Positive normalized families for the same original coordinates agree at
every common scale. The families supply their own regularity and integrability. -/
theorem PositiveNormalizedSplittingFamily.matrix_eq_of_common_scale
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ} {p : M}
    {ρ₁ ρ₂ ε₁ ε₂ R : ℝ} (F : PositiveNormalizedSplittingFamily g u p ρ₁ ε₁)
    (G : PositiveNormalizedSplittingFamily g u p ρ₂ ε₂)
    (hρ₁ : ρ₁ ≤ R) (hρ₂ : ρ₂ ≤ R) (hR : R ≤ 1) : F.matrix R = G.matrix R :=
  Matrix.eq_of_lower_triangular_positive_normalizations
    (F.lower R hρ₁ hR) (G.lower R hρ₂ hR)
    (F.positive_diagonal R hρ₁ hR) (G.positive_diagonal R hρ₂ hR)
    (F.normalizes_original_gram hρ₁ hR) (G.normalizes_original_gram hρ₂ hR)

end CheegerJiangNaber

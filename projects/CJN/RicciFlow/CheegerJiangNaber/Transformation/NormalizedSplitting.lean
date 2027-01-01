/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.MatrixStability
import RicciFlow.CheegerJiangNaber.Transformation.GramNormalization

/-! Exact positive Gram normalization preserving all CJN splitting bounds. -/

noncomputable section
open Manifold Matrix
open scoped Manifold ContDiff Matrix.Norms.Operator
namespace CheegerJiangNaber
open DifferentialGeometry

/-- Quantitative positive triangular normalization coefficient. The added one
also controls the original splitting tolerance in the stability argument. -/
def gramNormalizationLoss (k : ℕ) : ℝ :=
  2 * (k : ℝ) ^ 2 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k) + 1

theorem one_le_gramNormalizationLoss (k : ℕ) : 1 ≤ gramNormalizationLoss k := by
  unfold gramNormalizationLoss
  exact le_add_of_nonneg_left (by positivity)

/-- A uniform input tolerance for exact normalization with prescribed full
CJN output accuracy. It depends only on rank and output accuracy. -/
def gramNormalizationTolerance (k : ℕ) (ε : ℝ) : ℝ :=
  min (1 / (2 * ((k : ℝ) + 1)))
    (min (1 / gramNormalizationLoss k)
      (ε / (32 * ((k : ℝ) + 1) * gramNormalizationLoss k)))

theorem gramNormalizationTolerance_pos (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < gramNormalizationTolerance k ε := by
  have hL : 0 < gramNormalizationLoss k := lt_of_lt_of_le zero_lt_one
    (one_le_gramNormalizationLoss k)
  unfold gramNormalizationTolerance
  positivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- A sufficiently accurate actual CJN splitting can be normalized exactly
while retaining the full splitting conditions with any prescribed tolerance.
The normalizer is positive triangular and quantitatively near the identity. -/
theorem IsHarmonicSplittingOnBall.exists_normalized_splitting
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {p : M} {r δ ε : ℝ} (h : IsHarmonicSplittingOnBall g u p r δ)
    (hδ : δ ≤ gramNormalizationTolerance k ε) :
    ∃ A : Matrix (Fin k) (Fin k) ℝ, A.IsLowerTriangular ∧ (∀ a, 0 < A a a) ∧
      0 < A.det ∧ averagedGradientGram g (transformCoordinates A u) p r = 1 ∧
      IsHarmonicSplittingOnBall g (transformCoordinates A u) p r ε ∧
      ‖A - 1‖ ≤ gramNormalizationLoss k * δ := by
  have hδ0 := h.tolerance_pos
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hL1 := one_le_gramNormalizationLoss k
  have hL : 0 < gramNormalizationLoss k := by linarith
  have hδrank := hδ.trans (min_le_left _ _)
  have hδL := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδε := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hkδ : (k : ℝ) * δ ≤ 1 / 2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * ((k : ℝ) + 1))).mp hδrank
    nlinarith
  have hLδ : gramNormalizationLoss k * δ ≤ 1 := by
    have hh := (le_div_iff₀ hL).mp hδL
    nlinarith
  have hbudget : 32 * ((k : ℝ) + 1) * (gramNormalizationLoss k * δ) ≤ ε := by
    have hh := (le_div_iff₀
      (by positivity : 0 < 32 * ((k : ℝ) + 1) * gramNormalizationLoss k)).mp hδε
    nlinarith only [hh]
  obtain ⟨A, hAt, hAp, hdet, hnorm, hclose⟩ := h.exists_positive_gram_normalization hkδ
  have hδLδ : δ ≤ gramNormalizationLoss k * δ := by nlinarith
  have hA : ‖A - 1‖ ≤ gramNormalizationLoss k * δ := by
    apply hclose.trans
    unfold gramNormalizationLoss
    nlinarith
  have hsplit := ((h.mono hδLδ).matrix_of_norm_sub_one_le hLδ A hA).mono hbudget
  exact ⟨A, hAt, hAp, hdet, hnorm, hsplit, hA⟩

end CheegerJiangNaber

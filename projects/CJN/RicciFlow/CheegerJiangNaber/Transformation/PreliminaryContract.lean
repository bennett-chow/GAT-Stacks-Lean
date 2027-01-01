/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.GramNormalization

/-!
# A domain-correct preliminary transformation contract

This file records an open, quantitatively uniform contract for CJN Proposition 7.7.
The positive diagonal convention makes exact averaged Gram normalization unique.
Adjacent-scale comparisons are requested only when both scales belong to the
family's interval. The existence of this family is not proved here.
-/

noncomputable section
open Set Manifold MeasureTheory Matrix
open scoped Manifold ContDiff ENNReal ProbabilityTheory Matrix.Norms.Operator

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian.BonnetMyers Integral.Measure

universe u
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

section Family
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- One family of positive triangular, exactly Gram-normalized splittings on
an explicitly nonempty interval of scales. No condition is imposed on matrix
values outside `[r,1]`, and no theorem may use them without a domain proof. -/
structure PositiveNormalizedSplittingFamily (g : SmoothRiemannianMetric I M)
    {k : ℕ} (u : Fin k → M → ℝ) (p : M) (r ε : ℝ) where
  radius_pos : 0 < r
  radius_le_one : r ≤ 1
  matrix : ℝ → Matrix (Fin k) (Fin k) ℝ
  lower : ∀ s, r ≤ s → s ≤ 1 → (matrix s).IsLowerTriangular
  positive_diagonal : ∀ s, r ≤ s → s ≤ 1 → ∀ a, 0 < matrix s a a
  splitting : ∀ s, r ≤ s → s ≤ 1 →
    IsHarmonicSplittingOnBall g (transformCoordinates (matrix s) u) p s ε
  normalized : ∀ s, r ≤ s → s ≤ 1 →
    averagedGradientGram g (transformCoordinates (matrix s) u) p s = 1

/-- The interval is nonempty, so a family includes a genuine splitting and
has positive output tolerance. -/
theorem PositiveNormalizedSplittingFamily.tolerance_pos
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ} {p : M} {r ε : ℝ}
    (F : PositiveNormalizedSplittingFamily g u p r ε) : 0 < ε :=
  (F.splitting r le_rfl F.radius_le_one).tolerance_pos

/-- Every matrix at an allowed scale has positive determinant. -/
theorem PositiveNormalizedSplittingFamily.det_pos
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ} {p : M} {r ε : ℝ}
    (F : PositiveNormalizedSplittingFamily g u p r ε) {s : ℝ}
    (hrs : r ≤ s) (hs : s ≤ 1) : 0 < (F.matrix s).det := by
  rw [Matrix.det_of_isLowerTriangular _ (F.lower s hrs hs)]
  exact Finset.prod_pos (fun a _ => F.positive_diagonal s hrs hs a)

end Family

/-- Proposed domain-correct version of Proposition 7.7. The threshold is
uniform in the manifold, rank, map and lowest scale. The matrix family is
positive on the diagonal, as required by the source's uniqueness argument.
The adjacent estimate is required only when both indices lie in `[r₀,1]`.
This is an open proposition definition, not a proof of the proposition. -/
def PreliminaryTransformation (n : ℕ) (v : ℝ) : Prop :=
  ∀ hn : 0 < n, 0 < v →
    letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
    ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p : M),
      RicciBoundedBelow g (-((n : ℝ) - 1) * δ ^ 2) →
      (letI : MeasurableSpace M := borel M
       letI : BorelSpace M := ⟨rfl⟩
       v ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p 1)) →
      ∀ k : ℕ, k ≤ n → ∀ u : Fin k → M → ℝ,
      IsHarmonicSplittingOnBall g u p 2 δ → ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ 1 →
      (∀ s : ℝ, r₀ ≤ s → s ≤ 1 →
        IsSmoothQuantitativelySymmetric g hg k (δ ^ 2) (Real.toNNReal s) p ∧
        ¬ IsSmoothQuantitativelySymmetric g hg (k + 1) η (Real.toNNReal s) p) →
      ∃ F : PositiveNormalizedSplittingFamily g u p r₀ ε,
        ∀ s : ℝ, r₀ ≤ s → 2 * s ≤ 1 →
          ‖F.matrix s * (F.matrix (2 * s))⁻¹ - 1‖ ≤ ε

end CheegerJiangNaber

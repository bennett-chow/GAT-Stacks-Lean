/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.Isoperimetry.Local
import RicciFlow.Analysis.Integration.Measure.PartialChartComparison

/-! # Isoperimetric distortion with actual extended area and volume -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Integration.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Geometry.Comparison.Isoperimetry

/-- The exact dimension-dependent loss in the area-volume inequality. This
algebraic implication remains valid when the boundary measure is infinite. -/
theorem isoperimetric_distortion_ennreal (n : ℕ)
    {d c L K V W A B : ℝ≥0∞}
    (hV : W ≤ L ^ n * V) (hA : A ≤ K ^ (n - 1) * B)
    (hiso : c * V ^ (n - 1) ≤ A ^ n)
    (hloss : d * L ^ (n * (n - 1)) * K ^ (n * (n - 1)) ≤ 1) :
    d * c * W ^ (n - 1) ≤ B ^ n := by
  calc
    d * c * W ^ (n - 1) ≤ d * c * (L ^ n * V) ^ (n - 1) :=
      by gcongr
    _ = (d * L ^ (n * (n - 1))) * (c * V ^ (n - 1)) := by
      rw [mul_pow, ← pow_mul]
      ring
    _ ≤ (d * L ^ (n * (n - 1))) * A ^ n := by gcongr
    _ ≤ (d * L ^ (n * (n - 1))) * (K ^ (n - 1) * B) ^ n :=
      by gcongr
    _ = (d * L ^ (n * (n - 1)) * K ^ (n * (n - 1))) * B ^ n := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm (n - 1) n]
      ring
    _ ≤ 1 * B ^ n := by gcongr
    _ = B ^ n := one_mul _

variable {n : ℕ} {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} [I.Boundaryless]
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'} [J.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space M] [SigmaCompactSpace M] [T2Space N] [SigmaCompactSpace N]

/-- A proved source isoperimetric inequality transfers through a controlled
chart with the exact dimensional distortion. It is not an assertion of the
still-required sharp Euclidean isoperimetric theorem. -/
theorem isoperimetricInequality_image_of_metric_comparison
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (Φ : PartialDiffeomorph I J M N ∞) (U : TopologicalSpace.Opens M)
    (hU : (U : Set M) ⊆ Φ.source) {L K δ : ℝ} (hL : 0 < L) (hK : 0 < K)
    (hupper : ∀ x ∈ U, ∀ v : TangentSpace I x,
      h.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x v) ≤ L ^ 2 * g.inner x v v)
    (hlower : ∀ x ∈ U, ∀ v : TangentSpace I x,
      g.inner x v v ≤ K ^ 2 *
        h.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x v))
    (hloss : ENNReal.ofReal (1 - δ) * ENNReal.ofReal L ^ (n * (n - 1)) *
      ENNReal.ofReal K ^ (n * (n - 1)) ≤ 1)
    {S : Set M} (hcompact : IsCompact (closure S)) (hS : closure S ⊆ U)
    (hiso : IsoperimetricInequality g 0 S) :
    IsoperimetricInequality h δ (Φ '' S) := by
  have hV := partial_chart_volume_image_le g h Φ U hU hL hupper
    (subset_closure.trans hS)
  have hA := partial_chart_boundaryArea_le_image g h Φ U hU hK hlower hcompact hS
  simp only [IsoperimetricInequality, sub_zero, ENNReal.ofReal_one, one_mul,
    finrank_euclideanSpace, Fintype.card_fin] at hiso ⊢
  exact isoperimetric_distortion_ennreal n hV hA hiso hloss

end RicciFlow.Geometry.Comparison.Isoperimetry

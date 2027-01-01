/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.L2Pairing

/-!
# Volume averages of actual form-family norms

Compact integrability and monotonicity turn a nonnegative uniform bound on the
normalized metric norm into the identical bound on its actual L2 volume average.
The empty manifold and zero measure case are included.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.DifferentialForm
open Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {σ : Type*} [Fintype σ]
/-- A pointwise bound on the actual normalized form-family norm bounds its volume average. -/
theorem sum_l2Pairing_average_le (g : SmoothRiemannianMetric I M)
    {k : ℕ} (α : σ → DifferentialForm I M k) {a : ℝ} (ha : 0 ≤ a)
    (hα : ∀ x, ∑ j, (normalizedMetric g k).inner x (α j x) (α j x) ≤ a) :
    ((riemannianVolumeMeasure I M g).real Set.univ)⁻¹ *
      (∑ j, l2Pairing g k (α j) (α j)) ≤ a := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have h := integral_mono (integrable_finsetSum Finset.univ fun j _ =>
    integrable_normalizedMetric_inner g (α j) (α j)) (integrable_const a) hα
  rw [integral_finsetSum _ (fun j _ => integrable_normalizedMetric_inner g (α j) (α j)),
    integral_const] at h
  change (∑ j, l2Pairing g k (α j) (α j)) ≤ μ.real Set.univ * a at h
  have hv : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
  have hh := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hv)
  change (μ.real Set.univ)⁻¹ * (∑ j, l2Pairing g k (α j) (α j)) ≤ a
  by_cases hz : μ.real Set.univ = 0
  · simpa only [hz, inv_zero, zero_mul] using ha
  · exact hh.trans_eq (by rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul])
end DifferentialGeometry.DifferentialForm

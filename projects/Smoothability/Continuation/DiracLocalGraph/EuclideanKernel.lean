import Smoothability.Analysis.HaarMollifier
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Specialization to the exact ordinary Euclidean volume used by local graph limits. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace Smoothability.DiracLocalGraph

/-- The existing actual Haar mollifier, for ordinary Euclidean volume. -/
theorem exists_euclidean_unit_mollifier (n : ℕ) :
    ∃ κ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧
      tsupport κ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      (∀ x, 0 ≤ κ x) ∧
      (∫ x, κ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n)))) = 1 :=
  Smoothability.exists_original_haar_mollifier
    (volume : Measure (EuclideanSpace ℝ (Fin n)))

end Smoothability.DiracLocalGraph

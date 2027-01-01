import Mathlib.Basic.Real.Basic

/-! Composition of actual nonnegative graph bounds on a specified supported family. -/
namespace Smoothability.DiracSupportedGraph
/-- Compose a global graph estimate with a proved coordinate estimate on a supported family. -/
theorem exists_bound_on_comp {S : Type*} (p : S → Prop) (H G N : S → ℝ)
    (hH : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, H s ≤ C * G s)
    (hG : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, p s → G s ≤ C * N s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, p s → H s ≤ C * N s := by
  obtain ⟨A, hA, ha⟩ := hH
  obtain ⟨B, hB, hb⟩ := hG
  refine ⟨A * B, mul_nonneg hA hB, fun s hs => ?_⟩
  exact (ha s).trans ((mul_le_mul_of_nonneg_left (hb s hs) hA).trans_eq
    (mul_assoc A B (N s)).symm)
end Smoothability.DiracSupportedGraph

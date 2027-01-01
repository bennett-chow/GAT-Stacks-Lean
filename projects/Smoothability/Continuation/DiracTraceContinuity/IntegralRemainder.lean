import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Integration of a uniform finite-expansion remainder in the same finite measure. -/
noncomputable section
open MeasureTheory Set
namespace MeasureTheory
variable {X E ι : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A uniform error bound for a finite linear combination integrates with exactly the total
measure factor, retaining the same coefficient functions and weights. -/
theorem norm_integral_sub_finsetSum_smul_le (μ : Measure X) [IsFiniteMeasure μ]
    (s : Finset ι) (w : ι → ℝ) (A : ι → X → E) (H : X → E) (C : ℝ)
    (hA : ∀ k ∈ s, Integrable (A k) μ) (hH : Integrable H μ)
    (h : ∀ᵐ x ∂μ, ‖H x - ∑ k ∈ s, w k • A k x‖ ≤ C) :
    ‖(∫ x, H x ∂μ) - ∑ k ∈ s, w k • ∫ x, A k x ∂μ‖ ≤ C * μ.real univ := by
  have hp : Integrable (fun x => ∑ k ∈ s, w k • A k x) μ :=
    integrable_finsetSum s (fun k hk => (hA k hk).smul (w k))
  have hb := norm_integral_le_of_norm_le_const h
  rw [integral_sub hH hp, integral_finsetSum s (f := fun k x => w k • A k x)
    (fun k hk => (hA k hk).smul (w k))] at hb
  simpa only [integral_smul] using hb

end MeasureTheory

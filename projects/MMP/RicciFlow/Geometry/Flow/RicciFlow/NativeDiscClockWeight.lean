/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockPole

/-! # Prescribing the projective cost of a logarithmic weight -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Use all entries of a homogeneous family at once.
The constant in the denominator has zero Levi form. -/
def nativeDiscClockWeightContract : Prop :=
  ∀ {E ι β : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] [Fintype β] (F : ι → E → ℂ) (Z : β → E → ℂ) (x : E)
    (q : E → ℝ) (N : ℕ) (C c : ℝ),
    0 < N → 0 < C → 0 < c →
    (∀ i, ContDiffAt ℂ 2 (F i) x) → (∀ i, ContDiffAt ℂ 2 (Z i) x) →
    (∃ i, F i x ≠ 0) → (∃ i, Z i x ≠ 0) →
    let t := fun y => ∑ i, ‖Z i y‖ ^ 2
    (∀ᶠ y in 𝓝 x, q y = (∑ i, ‖F i y‖ ^ 2) / (C * t y ^ N)) →
    ∀ w, 0 ≤ c * nativeDiscLevi (Real.log ∘ t) x w +
      nativeDiscLevi (fun y => c / N * Real.log (q y)) x w

/-- Cancel the degree against the chosen coefficient, retaining
the nonnegative Levi form of the entire numerator. -/
theorem native_disc_clock_weight : nativeDiscClockWeightContract := by
  intro E ι β _ _ _ _ F Z x q N C c hn hC hc hF hZ hf hz t hq v
  let s := fun y => ∑ i, ‖F i y‖ ^ 2
  obtain ⟨hu, h₁⟩ := native_disc_log_sum F x hF hf
  obtain ⟨ht, _⟩ := native_disc_log_sum Z x hZ hz
  have hst : ∀ᶠ y in 𝓝 x, 0 < s y ∧ 0 < t y ∧ q y = s y / (C * t y ^ N) := by
    obtain ⟨i, hi⟩ := hf
    obtain ⟨j, hj⟩ := hz
    filter_upwards [hq, (hF i).continuousAt.eventually (eventually_ne_nhds hi),
      (hZ j).continuousAt.eventually (eventually_ne_nhds hj)] with y hy hfy hzy
    exact ⟨Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by positivity⟩,
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, by positivity⟩, hy⟩
  obtain ⟨_, he⟩ := native_disc_log_ratio s t q x C (c / N) N hC hu ht hst
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  have h₀ : 0 ≤ c / (N : ℝ) * nativeDiscLevi (Real.log ∘ s) x v :=
    mul_nonneg (div_pos hc hn').le (h₁ v)
  rw [he v, mul_sub, ← mul_assoc, div_mul_cancel₀ _ hn'.ne']
  linarith only [h₀]

end DifferentialGeometry.PDE.RicciFlow
end

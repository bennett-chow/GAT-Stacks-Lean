/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.Compact

/-! # Derivative bounds for arbitrary smooth cutoff profiles -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Calculus

/-- Any smooth profile vanishing beyond two has bounded first and second
derivatives on the nonnegative half-line. No behavior at negative infinity is assumed. -/
theorem exists_cutoff_profile_derivative_bounds
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hη₀ : ∀ s, 2 ≤ s → η s = 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s, 0 ≤ s → |deriv η s| ≤ D ∧ |deriv (deriv η) s| ≤ D := by
  have h₁ : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη).2
  have h₂ : ContDiff ℝ ∞ (deriv (deriv η)) := (contDiff_infty_iff_deriv.mp h₁).2
  obtain ⟨D₁, hD₁⟩ := ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 3)).image h₁.continuous.abs).bddAbove
  obtain ⟨D₂, hD₂⟩ := ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 3)).image h₂.continuous.abs).bddAbove
  let D := max 0 (max D₁ D₂)
  have hD : 0 ≤ D := le_max_left _ _
  refine ⟨D, hD, ?_⟩
  intro s hs
  by_cases hsmall : s ≤ 3
  · exact ⟨(hD₁ ⟨s, ⟨hs, hsmall⟩, rfl⟩).trans
      ((le_max_left _ _).trans (le_max_right _ _)),
      (hD₂ ⟨s, ⟨hs, hsmall⟩, rfl⟩).trans
      ((le_max_right _ _).trans (le_max_right _ _))⟩
  · have hs₂ : 2 < s := by linarith [lt_of_not_ge hsmall]
    have he : η =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hs₂] with y hy
      exact hη₀ y hy.le
    have hd₁ : deriv η s = 0 := by simpa only [deriv_const] using he.deriv_eq
    have he' : deriv η =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [he.deriv] with y hy
      simpa only [deriv_const] using hy
    have hd₂ : deriv (deriv η) s = 0 := by
      simpa only [deriv_const] using he'.deriv_eq
    simpa only [hd₁, hd₂, abs_zero, and_self] using hD

end RicciFlow.Analysis.Calculus

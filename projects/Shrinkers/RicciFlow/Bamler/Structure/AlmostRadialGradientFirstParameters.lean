/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialPairingParameters

/-! # Numerical parameters for the first radial gradient moment

These coefficients supply the numerical threshold for the full-dimensional
frame reduction after Bamler III `eq_int_chi_X_small`. Actual geometric moments
and their assembly are separate dependencies.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Bamler.Structure

/-- The exact radius-normalized frame-error contribution to the first gradient moment. -/
def almostRadialGradientFirstError (n : ℕ) (ε δ : ℝ) : ℝ :=
  Real.sqrt (2 * (n : ℝ) ^ 2 * δ) *
    Real.sqrt ((32 * ((n : ℝ) / 2 + δ / ε) + 192 * (n : ℝ) ^ 2) / ε ^ 2)

/-- The full real limit is zero for every dimension and every real band parameter. -/
theorem tendsto_almostRadialGradientFirstError_zero (n : ℕ) (ε : ℝ) :
    Tendsto (almostRadialGradientFirstError n ε) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (almostRadialGradientFirstError n ε) := by
    unfold almostRadialGradientFirstError
    fun_prop
  simpa only [almostRadialGradientFirstError, mul_zero, Real.sqrt_zero, zero_mul]
    using hc.tendsto (0 : ℝ)

private theorem exists_radial_gradient_first_threshold (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0,
      δ₀ ≤ min ((min ε (1 / 4)) ^ 2 / 2)
        (almostRadialPairingThreshold n ((ε / 4) / ((n : ℝ) + 1))) ∧
      ∀ δ ∈ Ioc (0 : ℝ) δ₀, almostRadialGradientFirstError n ε δ ≤ ε / 2 := by
  let cap := min ((min ε (1 / 4)) ^ 2 / 2)
    (almostRadialPairingThreshold n ((ε / 4) / ((n : ℝ) + 1)))
  have hη : 0 < (ε / 4) / ((n : ℝ) + 1) := by positivity
  have hcap : 0 < cap := lt_min (by positivity)
    (almostRadialPairingThreshold_spec n hη).1
  have ht : ∀ᶠ δ in 𝓝 (0 : ℝ), almostRadialGradientFirstError n ε δ < ε / 2 :=
    (tendsto_almostRadialGradientFirstError_zero n ε).eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨ρ, hρ, hbound⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨min cap (ρ / 2), lt_min hcap (half_pos hρ), min_le_left _ _, ?_⟩
  intro δ hδ
  apply (hbound ?_).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1.le]
  exact (hδ.2.trans (min_le_right _ _)).trans_lt (half_lt_self hρ)

/-- A dimension/band threshold, positive for positive epsilon and zero otherwise. -/
def almostRadialGradientFirstThreshold (n : ℕ) (ε : ℝ) : ℝ :=
  if h : 0 < ε then Classical.choose (exists_radial_gradient_first_threshold n h) else 0

/-- Moment and pairing caps and the half-epsilon error bound, including the threshold endpoint. -/
theorem almostRadialGradientFirstThreshold_spec (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < almostRadialGradientFirstThreshold n ε ∧
      almostRadialGradientFirstThreshold n ε ≤ (min ε (1 / 4)) ^ 2 / 2 ∧
      almostRadialGradientFirstThreshold n ε ≤
        almostRadialPairingThreshold n ((ε / 4) / ((n : ℝ) + 1)) ∧
      ∀ δ ∈ Ioc (0 : ℝ) (almostRadialGradientFirstThreshold n ε),
        almostRadialGradientFirstError n ε δ ≤ ε / 2 := by
  have hh := Classical.choose_spec (exists_radial_gradient_first_threshold n hε)
  simp only [almostRadialGradientFirstThreshold, dite_eq_left hε]
  exact ⟨hh.1, hh.2.1.trans (min_le_left _ _), hh.2.1.trans (min_le_right _ _), hh.2.2⟩

end RicciFlow.Bamler.Structure

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.Real.Lemmas

/-! # A uniform forward step and dimensionless concentration radius -/
noncomputable section
open Set Filter Real
open scoped Topology
namespace BryantBlueprint.SphericalEnd

/-- A single time step fits the preceding interval, the entropy tolerance, and the
spatial coordinate ball after heat rescaling. -/
theorem exists_round_forward_heat_step {a b β d : ℝ} (hab : a < b) (hb : b < 0)
    (hβ : 0 < β) (hd : 0 < d) (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ a < b-3*δ ∧ b+δ < 0 ∧ 5*δ < β ∧ 3*δ < d ∧ sqrt (5*δ)*M < d := by
  have h₁ : ∀ᶠ x : ℝ in 𝓝 0, a < b-3*x := (continuous_const.continuousAt).eventually_lt
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt (by simpa)
  have h₂ : ∀ᶠ x : ℝ in 𝓝 0, b+x < 0 := (continuous_const.add continuous_id).continuousAt
    |>.eventually_lt continuousAt_const (by simpa)
  have h₃ : ∀ᶠ x : ℝ in 𝓝 0, 5*x < β := (continuous_const.mul continuous_id).continuousAt
    |>.eventually_lt continuousAt_const (by simpa)
  have h₄ : ∀ᶠ x : ℝ in 𝓝 0, 3*x < d := (continuous_const.mul continuous_id).continuousAt
    |>.eventually_lt continuousAt_const (by simpa)
  have h₅ : ∀ᶠ x : ℝ in 𝓝 0, sqrt (5*x)*M < d :=
    (((continuous_const.mul continuous_id).sqrt).mul continuous_const).continuousAt
      |>.eventually_lt continuousAt_const (by simpa)
  have h := (h₁.and (h₂.and (h₃.and (h₄.and h₅)))).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  exact (hp.and h).exists

/-- Actual terminal times vary. The inverse heat length remains bounded when the
selected earlier lag is at least one quarter of the limiting physical lag. -/
theorem normalized_center_radius_le {C T τ : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ)
    (h : T ≤ 4 * τ) : 3*sqrt (C*T)/sqrt τ ≤ 6*sqrt C := by
  rw [div_le_iff₀ (sqrt_pos.mpr hτ),sqrt_mul hC]
  have hh := sqrt_le_sqrt h
  have h₄ : sqrt 4 = 2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 4),sqrt_nonneg 4]
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 4),h₄] at hh
  nlinarith only [mul_le_mul_of_nonneg_left hh (sqrt_nonneg C)]
end BryantBlueprint.SphericalEnd

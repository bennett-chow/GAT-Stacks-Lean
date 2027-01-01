/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Parameters for the Gaussian kernel improvement

These explicit choices satisfy the two exponent restrictions in the proof
of `Lem_Gaussian_estimate`, Bamler I, arXiv:2008.07093v3, lines 1690–1692.
The time parameter also controls the nonnegative scalar deficit. Both
choices precede all geometric data and vary continuously on their domains.

This is numerical support for the improvement argument, not a Gaussian
kernel theorem or an assumed improvement estimate.
-/

set_option autoImplicit false
noncomputable section

namespace RicciFlow.Bamler.HeatKernelBootstrap

/-- The interpolation parameter leaves a strict positive Gaussian width
margin and stays at most one half. -/
def gaussianInterpolationParameter (ε : ℝ) : ℝ := min (1 / 2) (ε / 112)

/-- The early-time fraction satisfies both the Gaussian exponent
restriction and the scalar waiting restriction. Here `Q` is the positive
trial width and `κ` is the nonnegative scalar deficit. -/
def gaussianTimeParameter (ε Q κ : ℝ) : ℝ :=
  min (1 / 2) (min
    (gaussianInterpolationParameter ε ^ 2 * (8 + ε / 2) /
      (3 * Q * (1 + gaussianInterpolationParameter ε) ^ 3))
    (1 / (1 + κ)))

/-- The interpolation choice makes the later-distance coefficient
nonpositive in the source's exponent comparison. -/
theorem gaussianInterpolationParameter_bounds {ε : ℝ} (hε : 0 < ε) :
    0 < gaussianInterpolationParameter ε ∧
      gaussianInterpolationParameter ε ≤ 1 / 2 ∧
      (1 + gaussianInterpolationParameter ε) ^ 3 / (8 + ε / 2) ≤ 1 / 8 := by
  let β := gaussianInterpolationParameter ε
  have hβ : 0 < β := lt_min (by norm_num) (div_pos hε (by norm_num))
  have hhalf : β ≤ 1 / 2 := min_le_left _ _
  have hsmall : β ≤ ε / 112 := min_le_right _ _
  have hβ1 : β ≤ 1 := by linarith only [hhalf]
  have hs : β ^ 2 ≤ β := by nlinarith only [mul_nonneg hβ.le (sub_nonneg.mpr hβ1)]
  have hc : β ^ 3 ≤ β := by
    have hh := mul_le_mul_of_nonneg_left hs hβ.le
    nlinarith only [hh, hs]
  have hcube : (1 + β) ^ 3 ≤ 1 + 7 * β := by nlinarith only [hs, hc]
  refine ⟨hβ, hhalf, ?_⟩
  apply (div_le_iff₀ (show (0 : ℝ) < 8 + ε / 2 by positivity)).mpr
  change (1 + β) ^ 3 ≤ _
  nlinarith only [hcube, hsmall]

/-- The early-time fraction is positive, at most one half, makes the
earlier-distance coefficient nonpositive, and controls the scalar deficit. -/
theorem gaussianTimeParameter_bounds {ε Q κ : ℝ}
    (hε : 0 < ε) (hQ : 0 < Q) (hκ : 0 ≤ κ) :
    0 < gaussianTimeParameter ε Q κ ∧
      gaussianTimeParameter ε Q κ ≤ 1 / 2 ∧
      3 * (1 + gaussianInterpolationParameter ε) ^ 3 /
          (gaussianInterpolationParameter ε * (8 + ε / 2)) ≤
        gaussianInterpolationParameter ε / (gaussianTimeParameter ε Q κ * Q) ∧
      gaussianTimeParameter ε Q κ * κ ≤ 1 := by
  let β := gaussianInterpolationParameter ε
  let θ := gaussianTimeParameter ε Q κ
  have hβ : 0 < β := (gaussianInterpolationParameter_bounds hε).1
  have hD : (0 : ℝ) < 8 + ε / 2 := by positivity
  have hden : 0 < 3 * Q * (1 + β) ^ 3 := by positivity
  have hθ : 0 < θ := lt_min (by norm_num)
    (lt_min (div_pos (mul_pos (sq_pos_of_pos hβ) hD) hden)
      (div_pos (by norm_num) (by positivity)))
  have hhalf : θ ≤ 1 / 2 := min_le_left _ _
  have hgauss : θ ≤ β ^ 2 * (8 + ε / 2) / (3 * Q * (1 + β) ^ 3) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hscalar : θ ≤ 1 / (1 + κ) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨hθ, hhalf, ?_, ?_⟩
  · apply (div_le_div_iff₀ (mul_pos hβ hD) (mul_pos hθ hQ)).mpr
    have hh := (le_div_iff₀ hden).mp hgauss
    nlinarith only [hh]
  · have hh := (le_div_iff₀ (show 0 < 1 + κ by positivity)).mp hscalar
    change θ * κ ≤ 1
    nlinarith only [hh, hθ]

/-- The interpolation choice is continuous even at its transition point. -/
theorem continuous_gaussianInterpolationParameter :
    Continuous gaussianInterpolationParameter :=
  continuous_const.min (continuous_id.div_const 112)

/-- Joint continuity of the early-time choice on the natural positive-width,
positive-slack and nonnegative-deficit parameter domain. -/
theorem continuousAt_gaussianTimeParameter {ε Q κ : ℝ}
    (hε : 0 < ε) (hQ : 0 < Q) (hκ : 0 ≤ κ) :
    ContinuousAt (fun p : ℝ × (ℝ × ℝ) => gaussianTimeParameter p.1 p.2.1 p.2.2)
      (ε, Q, κ) := by
  have hβ : 0 < gaussianInterpolationParameter ε :=
    (gaussianInterpolationParameter_bounds hε).1
  unfold gaussianTimeParameter
  have hb : ContinuousAt
      (fun p : ℝ × (ℝ × ℝ) => gaussianInterpolationParameter p.1) (ε, Q, κ) :=
    continuous_gaussianInterpolationParameter.continuousAt.comp continuousAt_fst
  have hfirst : ContinuousAt (fun p : ℝ × (ℝ × ℝ) =>
      gaussianInterpolationParameter p.1 ^ 2 * (8 + p.1 / 2) /
        (3 * p.2.1 * (1 + gaussianInterpolationParameter p.1) ^ 3)) (ε, Q, κ) :=
    ((hb.pow 2).mul (continuousAt_const.add (continuousAt_fst.div_const 2))).div
      ((continuousAt_const.mul continuousAt_snd.fst).mul
        ((continuousAt_const.add hb).pow 3)) (by positivity)
  have hsecond : ContinuousAt (fun p : ℝ × (ℝ × ℝ) => 1 / (1 + p.2.2)) (ε, Q, κ) :=
    continuousAt_const.div (continuousAt_const.add continuousAt_snd.snd) (by positivity)
  exact continuousAt_const.min (hfirst.min hsecond)

end RicciFlow.Bamler.HeatKernelBootstrap

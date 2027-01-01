/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.GradientAlmostConstantRate
import RicciFlow.Bamler.Structure.GradientAlmostConstantContinuity

/-! # An explicit continuous gradient-almost-constant threshold -/

set_option autoImplicit false
noncomputable section
open Set

namespace RicciFlow.Bamler.Structure

/-- A closed formula for the smallness threshold, with no geometric data.
The absolute value makes the denominator positive for all real inputs. -/
def continuousGradientAlmostConstantThreshold (n : ℕ) (Y ε A δstar : ℝ) : ℝ :=
  min (ε / 2) (min 1 ((δstar / (1 + |gradientAlmostConstantBound n Y ε A 1|)) ^ 4))

/-- The explicit threshold is positive for positive band and error tolerances. -/
theorem continuousGradientAlmostConstantThreshold_pos
    (n : ℕ) (Y A : ℝ) {ε δstar : ℝ} (hε : 0 < ε) (hδstar : 0 < δstar) :
    0 < continuousGradientAlmostConstantThreshold n Y ε A δstar := by
  unfold continuousGradientAlmostConstantThreshold
  positivity

/-- The threshold is jointly continuous throughout its natural parameter domain. -/
theorem continuousAt_continuousGradientAlmostConstantThreshold
    {X : Type*} [TopologicalSpace X] (n : ℕ) {Y ε A δstar : X → ℝ} {x : X}
    (hY : ContinuousAt Y x) (hε : ContinuousAt ε x)
    (hA : ContinuousAt A x) (hδstar : ContinuousAt δstar x) (hε0 : ε x ≠ 0) :
    ContinuousAt
      (fun y => continuousGradientAlmostConstantThreshold n (Y y) (ε y) (A y) (δstar y)) x := by
  have hB : ContinuousAt
      (fun y => gradientAlmostConstantBound n (Y y) (ε y) (A y) 1) x :=
    continuousAt_gradientAlmostConstantBound n hY hε hA continuousAt_const hε0
  have hd : 1 + |gradientAlmostConstantBound n (Y x) (ε x) (A x) 1| ≠ 0 := by positivity
  have hratio := hδstar.div (continuousAt_const.add hB.abs) hd
  unfold continuousGradientAlmostConstantThreshold
  exact (hε.div_const 2).min (continuousAt_const.min (hratio.pow 4))

/-- Under the natural nonnegative budget assumptions, the explicit threshold
controls the actual error at every selfsimilarity parameter below it. -/
theorem continuousGradientAlmostConstantThreshold_spec
    (n : ℕ) {Y ε A δstar : ℝ} (hY : 0 ≤ Y) (hε : 0 < ε)
    (hA : 0 ≤ A) (hδstar : 0 < δstar) :
    continuousGradientAlmostConstantThreshold n Y ε A δstar ≤ ε / 2 ∧
      continuousGradientAlmostConstantThreshold n Y ε A δstar ≤ 1 ∧
      ∀ δ ∈ Icc (0 : ℝ) (continuousGradientAlmostConstantThreshold n Y ε A δstar),
        gradientAlmostConstantBound n Y ε A δ ≤ δstar := by
  let B := gradientAlmostConstantBound n Y ε A 1
  let c := δstar / (1 + |B|)
  have hc : 0 < c := by dsimp only [c]; positivity
  have htε : continuousGradientAlmostConstantThreshold n Y ε A δstar ≤ ε / 2 :=
    min_le_left _ _
  have ht1 : continuousGradientAlmostConstantThreshold n Y ε A δstar ≤ 1 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have htc : continuousGradientAlmostConstantThreshold n Y ε A δstar ≤ c ^ 4 :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨htε, ht1, ?_⟩
  intro δ hδ
  have hroot : Real.sqrt (Real.sqrt δ) ≤ c := by
    rw [Real.sqrt_le_left hc.le, Real.sqrt_le_left (sq_nonneg c)]
    simpa only [← pow_mul] using hδ.2.trans htc
  have hB : 0 ≤ B := by
    dsimp only [B]
    unfold gradientAlmostConstantBound selfsimilarPotentialComparisonBound
      selfsimilarPotentialVariationBound selfsimilarHeatResidualProductBound
      gradientPotentialFluctuationBound
    positivity
  calc
    gradientAlmostConstantBound n Y ε A δ ≤ Real.sqrt (Real.sqrt δ) * B :=
      gradientAlmostConstantBound_le_sqrt_sqrt_mul n hY hε hA ⟨hδ.1, hδ.2.trans ht1⟩
    _ ≤ c * |B| := mul_le_mul hroot (le_abs_self B) hB hc.le
    _ ≤ c * (1 + |B|) := mul_le_mul_of_nonneg_left (by linarith) hc.le
    _ = δstar := div_mul_cancel₀ δstar (by positivity)

end RicciFlow.Bamler.Structure

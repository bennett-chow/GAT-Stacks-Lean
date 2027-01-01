/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.GradientAlmostConstantContinuousThreshold

/-! # A continuous threshold for inner products of gradients -/

set_option autoImplicit false
noncomputable section

namespace RicciFlow.Bamler.Structure

/-- The sum/difference budgets enlarge the small parameter by four and
the large budget by 256. The extra cap keeps the enlarged selfsimilarity
parameter below one. -/
def gradientInnerAlmostConstantThreshold (n : ℕ) (Y ε A δstar : ℝ) : ℝ :=
  min (1 / 8) (continuousGradientAlmostConstantThreshold n Y ε (256 * A) (2 * δstar) / 4)

/-- The threshold is positive throughout the natural tolerance domain. -/
theorem gradientInnerAlmostConstantThreshold_pos
    (n : ℕ) (Y A : ℝ) {ε δstar : ℝ} (hε : 0 < ε) (hδstar : 0 < δstar) :
    0 < gradientInnerAlmostConstantThreshold n Y ε A δstar := by
  have hp := continuousGradientAlmostConstantThreshold_pos n Y (256 * A) hε
    (mul_pos (by norm_num : (0 : ℝ) < 2) hδstar)
  unfold gradientInnerAlmostConstantThreshold
  positivity

/-- The threshold is jointly continuous, without auxiliary geometric data. -/
theorem continuousAt_gradientInnerAlmostConstantThreshold
    {X : Type*} [TopologicalSpace X] (n : ℕ) {Y ε A δstar : X → ℝ} {x : X}
    (hY : ContinuousAt Y x) (hε : ContinuousAt ε x)
    (hA : ContinuousAt A x) (hδstar : ContinuousAt δstar x) (hε0 : ε x ≠ 0) :
    ContinuousAt
      (fun y => gradientInnerAlmostConstantThreshold n (Y y) (ε y) (A y) (δstar y)) x := by
  have hc := continuousAt_continuousGradientAlmostConstantThreshold n hY hε
    (hA.const_mul 256) (hδstar.const_mul 2) hε0
  exact continuousAt_const.min (hc.div_const 4)

end RicciFlow.Bamler.Structure

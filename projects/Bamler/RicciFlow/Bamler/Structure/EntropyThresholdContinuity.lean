/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostSelfsimilar

/-! # Positive-tolerance continuity of the existing entropy threshold -/

set_option autoImplicit false
noncomputable section
open Set
namespace RicciFlow.Bamler.Structure

/-- The canonical threshold varies continuously where the target tolerance is positive. -/
theorem continuousOn_selfsimilarEntropyThreshold :
    ContinuousOn (fun z : ℝ × ℝ => selfsimilarEntropyThreshold z.1 z.2)
      {z | 0 < z.2} := by
  intro z hz
  have hε : 0 < z.2 := hz
  have hq : ContinuousAt (fun w : ℝ × ℝ => max w.1 0 / w.2) z :=
    (continuous_fst.max continuous_const).continuousAt.div continuous_snd.continuousAt hε.ne'
  have hden : 2 * (1 + max z.1 0 / z.2) ≠ 0 := by
    have hh : 0 ≤ max z.1 0 / z.2 := div_nonneg (le_max_right _ _) hε.le
    positivity
  apply ContinuousAt.continuousWithinAt
  unfold selfsimilarEntropyThreshold
  exact continuousAt_const.min (continuous_snd.continuousAt.min
    (continuous_snd.continuousAt.div
      (continuousAt_const.mul (continuousAt_const.add hq)) hden))

end RicciFlow.Bamler.Structure

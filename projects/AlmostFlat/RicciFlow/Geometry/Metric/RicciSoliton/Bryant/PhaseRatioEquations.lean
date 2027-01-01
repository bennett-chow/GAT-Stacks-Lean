/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.PhaseSystem
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp

/-! # Actual phase ratio equations for asymptotic analysis

The exact identities do not by themselves prove limits or justify differentiating asymptotic
notation. Nonvanishing of the actual second phase component is explicit.
-/

namespace BryantPhase

/-- The ratio of actual phase components solves a genuine forced scalar linear equation. -/
theorem hasDerivAt_first_ratio {X Y : ℝ → ℝ} {t : ℝ}
    (hX : HasDerivAt X (BryantPhase.field (X t, Y t)).1 t)
    (hY : HasDerivAt Y (BryantPhase.field (X t, Y t)).2 t)
    (hne : Y t ≠ 0) :
    HasDerivAt (fun s => X s / Y s ^ 2)
      (1 - (1 - 2 * X t + 2 * X t ^ 2) * (X t / Y t ^ 2)) t := by
  convert hX.div (hY.pow 2) (pow_ne_zero 2 hne) using 1
  dsimp [BryantPhase.field]
  field_simp
  ring

/-- The reciprocal-square derivative is obtained from the actual ODE, not a limit expansion. -/
theorem hasDerivAt_reciprocal_square {X Y : ℝ → ℝ} {t : ℝ}
    (hY : HasDerivAt Y (BryantPhase.field (X t, Y t)).2 t)
    (hne : Y t ≠ 0) :
    HasDerivAt (fun s => (Y s ^ 2)⁻¹)
      (2 * (X t / Y t ^ 2) * (1 - 2 * X t)) t := by
  convert (hY.pow 2).inv (pow_ne_zero 2 hne) using 1
  dsimp [BryantPhase.field]
  field_simp
  ring

/-- Subtracting the prospective limiting ratio retains an exact, operative error equation. -/
theorem hasDerivAt_first_ratio_error {X Y : ℝ → ℝ} {t : ℝ}
    (hX : HasDerivAt X (BryantPhase.field (X t, Y t)).1 t)
    (hY : HasDerivAt Y (BryantPhase.field (X t, Y t)).2 t)
    (hne : Y t ≠ 0) :
    HasDerivAt (fun s => X s / Y s ^ 2 - 1)
      (-(1 - 2 * X t + 2 * X t ^ 2) * (X t / Y t ^ 2 - 1) +
        2 * X t * (1 - X t)) t := by
  convert (hasDerivAt_first_ratio hX hY hne).sub_const 1 using 1
  ring

/-- The second ratio satisfies another genuine stable scalar equation. -/
theorem hasDerivAt_second_ratio {X Y : ℝ → ℝ} {t : ℝ}
    (hX : HasDerivAt X (BryantPhase.field (X t, Y t)).1 t)
    (hY : HasDerivAt Y (BryantPhase.field (X t, Y t)).2 t)
    (hne : Y t ≠ 0) :
    HasDerivAt (fun s => (X s - Y s ^ 2) / Y s ^ 4)
      (-(1 - 4 * X t + 6 * X t ^ 2) * ((X t - Y t ^ 2) / Y t ^ 4) +
        (X t / Y t ^ 2) * (2 - 2 * X t)) t := by
  convert (hX.sub (hY.pow 2)).div (hY.pow 4) (pow_ne_zero 4 hne) using 1
  dsimp [BryantPhase.field]
  field_simp
  ring


/-- The first phase-ratio damping coefficient has a uniform positive lower bound. -/
theorem first_ratio_coefficient_lower (x : ℝ) :
    (1 / 2 : ℝ) ≤ 1 - 2 * x + 2 * x ^ 2 := by
  nlinarith [sq_nonneg (x - 1 / 2)]

/-- The second phase-ratio damping coefficient has a uniform positive lower bound. -/
theorem second_ratio_coefficient_lower (x : ℝ) :
    (1 / 3 : ℝ) ≤ 1 - 4 * x + 6 * x ^ 2 := by
  nlinarith [sq_nonneg (x - 1 / 3)]

end BryantPhase

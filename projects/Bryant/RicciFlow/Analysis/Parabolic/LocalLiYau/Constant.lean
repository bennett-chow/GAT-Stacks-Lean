/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.ChengYauConstant

/-! # A dimension-only constant for local Li--Yau control -/
noncomputable section
open DifferentialGeometry.Analysis.CutoffProfile
namespace RicciFlow.Analysis.Parabolic

/-- The fixed profile and dimension are the only inputs to this local heat
constant. In particular it is independent of volume and injectivity radius. -/
def localLiYauConstant (d : ℕ) : ℝ :=
  2 * (d : ℝ) * (2 + 5 * (d : ℝ) * derivBound +
    8 * ((d : ℝ) + 2) * Classical.choose exists_deriv_sq)

/-- The local heat constant is positive in positive dimension. -/
theorem localLiYauConstant_pos {d : ℕ} (hd : 0 < d) : 0 < localLiYauConstant d := by
  have hC := derivBound_nonneg
  have hA := (Classical.choose_spec exists_deriv_sq).1
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  unfold localLiYauConstant
  positivity

end RicciFlow.Analysis.Parabolic

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Derivative.Normalize
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! # Fréchet derivative of a normalized field

We apply the one-dimensional estimate of the pinned DifferentialGeometry
library along each affine line and take the operator norm.
-/
open NormedSpace
namespace RicciFlow.Analysis
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The variation of the direction of a nonzero field is bounded by its
relative variation in norm. -/
theorem norm_fderiv_normalize_le {W : E → F} {x : E}
    (hW : DifferentiableAt ℝ W x) (hx : W x ≠ 0) :
    ‖fderiv ℝ (fun z => normalize (W z)) x‖ ≤ ‖fderiv ℝ W x‖ / ‖W x‖ := by
  have hn : DifferentiableAt ℝ (fun z => normalize (W z)) x :=
    ((hW.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul hW
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  have hline : DifferentiableAt ℝ (fun t : ℝ => W (x + t • v)) 0 := hW.lineDifferentiableAt
  have he := DifferentialGeometry.Analysis.norm_deriv_normalize_le hline (by simpa using hx)
  have he' : ‖lineDeriv ℝ (fun z => normalize (W z)) x v‖ ≤
      ‖lineDeriv ℝ W x v‖ / ‖W x‖ := by simpa [lineDeriv] using he
  rw [hn.lineDeriv_eq_fderiv, hW.lineDeriv_eq_fderiv] at he'
  calc
    _ ≤ ‖fderiv ℝ W x v‖ / ‖W x‖ := he'
    _ ≤ (‖fderiv ℝ W x‖ * ‖v‖) / ‖W x‖ :=
      div_le_div_of_nonneg_right ((fderiv ℝ W x).le_opNorm v) (norm_nonneg _)
    _ = _ := by ring

end RicciFlow.Analysis

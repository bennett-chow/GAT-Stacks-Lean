/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.ExteriorPower

/-! # Unary realization of canonical musical forms

A continuous inner-product covector becomes a degree-one alternating form via the actual
`ContinuousAlternatingMap.ofSubsingleton` equivalence.

The determinant convention is Chow–Chow, *Lectures on Differential Geometry*, GSM245,
`tex/chow-lecture08.tex`, subsection “Differential forms on manifolds”, the displayed
simple-wedge determinant formula (line 308). The Ricci-flow consumer is Bamler,
arXiv:2009.03243v2, §17.2, `eq_omega_l_def`; the determinant norm identity occurs
in the proof of `Lem_transformation_estimates`. This is a pointwise unary identity.
-/

set_option autoImplicit false
noncomputable section

namespace exteriorPower

/-- The actual unary conversion of the inner covector is its canonical simple musical form. -/
theorem ofSubsingleton_innerSL_eq_musicalEquiv_ιMulti
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (u : V) :
    ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ u) =
      musicalEquiv 1 (ιMulti ℝ 1 (fun _ : Fin 1 => u)) := by
  ext v
  rw [musicalEquiv_ιMulti_apply, Matrix.det_unique]
  rfl

end exteriorPower

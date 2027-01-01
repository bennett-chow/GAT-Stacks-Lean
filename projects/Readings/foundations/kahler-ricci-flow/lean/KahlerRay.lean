/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A fixed class, a changing clock and the surface soliton test

The derivative of a rescaled metric is checked on a fixed pair of vectors.
The last two calculations concern the curvature of a gradient soliton on a surface.
-/

namespace RicciFlow.Geometry.KahlerRay

/-- The change from normalized to Ricci time has precisely the scale
factor as derivative. The nonzero rate and the exponential are explicit. -/
-- BEGIN READER time_derivative
theorem time_derivative {l : ℝ} (hl : l ≠ 0) (s : ℝ) :
    HasDerivAt (fun r : ℝ => (1 - Real.exp (-2 * l * r)) / (2 * l))
      (Real.exp (-2 * l * s)) s := by
  have hd := ((hasDerivAt_id' s).const_mul (-2 * l)).exp
  convert ((hasDerivAt_const s (1 : ℝ)).sub hd).div_const (2 * l) using 1
  field_simp
  ring
-- END READER time_derivative

/-- The normalized equation on a fixed pair. The hypotheses are the
time change, the scale derivative and one entry of the original flow. -/
-- BEGIN READER normalized_entry
theorem normalized_entry {t c u : ℝ → ℝ} {s l p : ℝ}
    (hc : c s ≠ 0) (ht : HasDerivAt t (c s) s)
    (hd : HasDerivAt c (-2 * l * c s) s)
    (hu : HasDerivAt u (-2 * p) (t s)) :
    HasDerivAt (fun r => u (t r) / c r)
      (-2 * p + 2 * l * (u (t s) / c s)) s := by
  convert (hu.comp s ht).div hd hc using 1
  · rfl
  simp only [Function.comp_apply]
  field_simp
  ring
-- END READER normalized_entry

/-- The curvature times the integrating factor has zero derivative on a curve. -/
-- BEGIN READER surface_derivative
theorem surface_derivative {K f : ℝ → ℝ} {a t : ℝ}
    (hf : HasDerivAt f a t) (hk : HasDerivAt K (K t * a) t) :
    HasDerivAt (fun r => K r * Real.exp (-f r)) 0 t := by
  convert hk.mul hf.neg.exp using 1
  ring
-- END READER surface_derivative

/-- A single zero of curvature on a connected gradient soliton surface
forces every other curvature to vanish. Constancy is the geometric input. -/
-- BEGIN READER one_zero
theorem one_zero {M : Type*} {K f : M → ℝ} {p : M} (hp : K p = 0)
    (h : ∀ q, K q * Real.exp (-f q) = K p * Real.exp (-f p)) (q : M) :
    K q = 0 := by
  have he := h q
  rw [hp, zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_right (Real.exp_pos _).ne'
-- END READER one_zero

end RicciFlow.Geometry.KahlerRay

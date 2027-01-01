/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # The actual time chain rule for a moving normed-space variable -/

set_option autoImplicit false
noncomputable section
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Differentiating a genuinely time-dependent input gives its fixed-input
time derivative plus the actual spatial derivative applied to the input velocity. -/
theorem DifferentiableAt.hasDerivAt_comp_time_curve
    {f : ℝ × F → G} {u : ℝ → F} {t : ℝ} {v : F}
    (hf : DifferentiableAt ℝ f (t, u t)) (hu : HasDerivAt u v t) :
    HasDerivAt (fun s => f (s, u s))
      (deriv (fun s => f (s, u t)) t + fderiv ℝ (fun w => f (t, w)) (u t) v) t := by
  have ht := hf.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (u t)))
  have hs := hf.hasFDerivAt.comp (u t)
    ((hasFDerivAt_const (t : ℝ) (u t)).prodMk (hasFDerivAt_id (u t)))
  have hc := hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hu)
  have he : (1, v) = ((1, 0) : ℝ × F) + (0, v) := by simp only [Prod.mk_add_mk, add_zero, zero_add]
  have htv : deriv (fun s => f (s, u t)) t = fderiv ℝ f (t, u t) (1, 0) := ht.deriv
  have hsv : fderiv ℝ (fun w => f (t, w)) (u t) v = fderiv ℝ f (t, u t) (0, v) := by
    change fderiv ℝ (f ∘ Prod.mk t) (u t) v = _
    rw [hs.fderiv]
    rfl
  rw [htv, hsv, ← map_add, ← he]
  exact hc

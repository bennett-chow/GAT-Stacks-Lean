/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

/-! Unelaborated SOURCE candidates; no kernel-check claim. -/

noncomputable section
namespace Pro.MovingMass
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Actual bilinear product rule keeps both path derivatives. -/
theorem mass_product_rule
    {M : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {dM : V →L[ℝ] V →L[ℝ] ℝ}
    {u v : ℝ → V} {du dv : V} {t : ℝ}
    (hM : HasDerivAt M dM t) (hu : HasDerivAt u du t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun r => M r (u r) (v r))
      (dM (u t) (v t) + M t du (v t) + M t (u t) dv) t := by
  simpa only [add_apply] using (hM.clm_apply hu).clm_apply hv
/-- Inverse time has derivative minus one, with no change of spatial measure hidden. -/
theorem reverse_coefficient_rule
    {M : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {dM : V →L[ℝ] V →L[ℝ] ℝ}
    {c τ : ℝ} (hM : HasDerivAt M dM (c - τ)) :
    HasDerivAt (fun q => M (c - q)) (-dM) τ := by
  have hclock : HasDerivAt (fun q : ℝ => c - q) (-1) τ :=
    HasDerivAt.const_sub c (hasDerivAt_id τ)
  simpa only [Function.comp_def, neg_one_smul] using hM.scomp τ hclock
/-- Ricci cancellation for covectors includes the negative scalar-volume term. -/
theorem covector_cancellation_algebra (G Q R : ℝ) :
    (2 * Q - R) - 2 * (G + Q) = -2 * G - R := by ring
/-- Reverse vectors have positive scalar mass variation but an extra R in the form. -/
theorem vector_cancellation_algebra (G Q R : ℝ) :
    (2 * Q + R) - 2 * (G + Q + R) = -2 * G - R := by ring
end Pro.MovingMass

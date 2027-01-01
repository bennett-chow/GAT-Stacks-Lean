/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The four-dimensional Bryant equations in radial distance

Write `p = b′`, `w = 1/b`, and `D = 3 p w - F′`, where the spherical orbits
have dimension three and the soliton convention is Ric + Hess F = 0. The
positive root of Hamilton's first integral eliminates the potential.
-/

noncomputable section
open scoped ContDiff
namespace BryantFour.Phase

/-- The positive branch of the generalized mean curvature at Hamilton scale `H`. -/
def drift (H p w : ℝ) : ℝ := √(H + (3 * p ^ 2 + 6) * w ^ 2)

/-- The autonomous equations for the warping slope and inverse radius. -/
def field (H : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  ((2 + u.1 ^ 2) * u.2 - drift H u.1 u.2 * u.1, -u.1 * u.2 ^ 2)

private theorem radicand_pos {H : ℝ} (hH : 0 < H) (p w : ℝ) :
    0 < H + (3 * p ^ 2 + 6) * w ^ 2 := by positivity

theorem drift_pos {H : ℝ} (hH : 0 < H) (p w : ℝ) : 0 < drift H p w :=
  Real.sqrt_pos.mpr (radicand_pos hH p w)

theorem drift_sq {H : ℝ} (hH : 0 < H) (p w : ℝ) :
    drift H p w ^ 2 = H + (3 * p ^ 2 + 6) * w ^ 2 :=
  Real.sq_sqrt (radicand_pos hH p w).le

theorem contDiff_drift {H : ℝ} (hH : 0 < H) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun u : ℝ × ℝ => drift H u.1 u.2) :=
  (contDiff_const.add (((contDiff_const.mul (contDiff_fst.pow 2)).add
    contDiff_const).mul (contDiff_snd.pow 2))).sqrt (fun u => (radicand_pos hH u.1 u.2).ne')

theorem contDiff_field {H : ℝ} (hH : 0 < H) (n : WithTop ℕ∞) : ContDiff ℝ n (field H) :=
  (((contDiff_const.add (contDiff_fst.pow 2)).mul contDiff_snd).sub
    ((contDiff_drift hH n).mul contDiff_fst)).prodMk
    (contDiff_fst.neg.mul (contDiff_snd.pow 2))

/-- The generalized mean curvature decreases at the rate `-3 (b′/b)²`. -/
theorem hasDerivAt_drift {H : ℝ} (hH : 0 < H) {p w : ℝ → ℝ} {t : ℝ}
    (hp : HasDerivAt p (field H (p t, w t)).1 t)
    (hw : HasDerivAt w (field H (p t, w t)).2 t) :
    HasDerivAt (fun s => drift H (p s) (w s)) (-3 * p t ^ 2 * w t ^ 2) t := by
  have hd := (((((hp.pow 2).const_mul 3).add_const 6).mul (hw.pow 2)).const_add H).sqrt
    (radicand_pos hH (p t) (w t)).ne'
  change HasDerivAt (fun s => drift H (p s) (w s)) (_ / (2 * drift H (p t) (w t))) t at hd
  convert hd using 1
  simp only [field, Pi.pow_apply]
  field_simp [(drift_pos hH (p t) (w t)).ne']
  ring

/-- Evolution of the radial acceleration. On the invariant strip the forcing
term is nonpositive, so initial strict concavity persists. -/
theorem hasDerivAt_field_fst {H : ℝ} (hH : 0 < H) {p w : ℝ → ℝ} {t : ℝ}
    (hp : HasDerivAt p (field H (p t, w t)).1 t)
    (hw : HasDerivAt w (field H (p t, w t)).2 t) :
    HasDerivAt (fun s => (field H (p s, w s)).1)
      ((2 * p t * w t - drift H (p t) (w t)) * (field H (p t, w t)).1
        - 2 * p t * (1 - p t ^ 2) * w t ^ 2) t := by
  have hd := ((((hp.pow 2).const_add 2).mul hw).sub ((hasDerivAt_drift hH hp hw).mul hp))
  change HasDerivAt (fun s => (field H (p s, w s)).1) _ t at hd
  convert hd using 1
  dsimp [field]
  ring

end BryantFour.Phase

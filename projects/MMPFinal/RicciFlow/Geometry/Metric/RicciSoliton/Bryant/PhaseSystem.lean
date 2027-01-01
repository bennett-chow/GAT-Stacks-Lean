/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-! # The regular three-dimensional Bryant phase field -/
noncomputable section
open scoped ContDiff
namespace BryantPhase

/-- The regular polynomial field in the coordinates `X = x/y`, `Y = 1/y`. -/
def field (p : ℝ × ℝ) : ℝ × ℝ :=
  (2 * p.1 ^ 3 - p.1 + p.2 ^ 2, p.2 * (2 * p.1 ^ 2 - p.1))

/-- The compact phase energy; its deficit controls radial reconstruction. -/
def energy (p : ℝ × ℝ) : ℝ := 2 * (p.1 ^ 2 + p.2 ^ 2)

/-- The actual phase field is smooth at every order, including on all faces
of a proposed invariant region. -/
theorem contDiff_field (n : WithTop ℕ∞) : ContDiff ℝ n field :=
  ((contDiff_const.mul (contDiff_fst.pow 3)).sub contDiff_fst |>.add
    (contDiff_snd.pow 2)).prodMk
      (contDiff_snd.mul ((contDiff_const.mul (contDiff_fst.pow 2)).sub contDiff_fst))

/-- Genuine phase derivatives give the exact energy evolution. -/
theorem hasDerivAt_energy {X Y : ℝ → ℝ} {t : ℝ}
    (hX : HasDerivAt X (field (X t, Y t)).1 t)
    (hY : HasDerivAt Y (field (X t, Y t)).2 t) :
    HasDerivAt (fun s => energy (X s, Y s))
      (-4 * X t ^ 2 * (1 - energy (X t, Y t))) t := by
  have h := ((hX.pow 2).add (hY.pow 2)).const_mul 2
  change HasDerivAt (fun s => 2 * (X s ^ 2 + Y s ^ 2)) _ t at h
  change HasDerivAt (fun s => 2 * (X s ^ 2 + Y s ^ 2)) _ t
  convert h using 1
  dsimp [field, energy]
  ring

/-- The first phase component satisfies a genuine scalar forced-linear
identity, useful for preservation of its strict negative sign. -/
theorem hasDerivAt_field_fst {X Y : ℝ → ℝ} {t : ℝ}
    (hX : HasDerivAt X (field (X t, Y t)).1 t)
    (hY : HasDerivAt Y (field (X t, Y t)).2 t) :
    HasDerivAt (fun s => (field (X s, Y s)).1)
      ((6 * X t ^ 2 - 1) * (field (X t, Y t)).1 +
        2 * Y t * (field (X t, Y t)).2) t := by
  have h := (((hX.pow 3).const_mul 2).sub hX).add (hY.pow 2)
  change HasDerivAt (fun s => 2 * X s ^ 3 - X s + Y s ^ 2) _ t at h
  change HasDerivAt (fun s => 2 * X s ^ 3 - X s + Y s ^ 2) _ t
  convert h using 1
  dsimp [field]
  ring

end BryantPhase

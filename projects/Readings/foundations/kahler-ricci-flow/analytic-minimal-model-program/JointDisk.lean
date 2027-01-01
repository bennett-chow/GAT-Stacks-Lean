/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.DiskMaximum
import RicciFlow.Analysis.Distribution.LeviTests
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module

/-! # Complex affine disks in a joint chart -/

open scoped ContDiff

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a chart point p, the spatial complex direction is determined
by v, Jv. The parameter direction is a + ic. -/
noncomputable def jointDisk (J : E → E) (p : E × ℝ × ℝ) (v : E) (a c : ℝ)
    (z : ℂ) : E × ℝ × ℝ :=
  (p.1 + z.re • v + z.im • J v, p.2.1 + z.re * a - z.im * c,
    p.2.2 + z.re * c + z.im * a)

variable (J : E → E) (p : E × ℝ × ℝ) (v : E) (a c : ℝ)

/-- The chart data in this formula are constant along the disk. -/
theorem contDiff_jointDisk : ContDiff ℝ ∞ (jointDisk J p v a c) := by
  have hr : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  exact ((contDiff_const.add (hr.smul contDiff_const)).add (hi.smul contDiff_const)).prodMk
    (((contDiff_const.add (hr.mul contDiff_const)).sub (hi.mul contDiff_const)).prodMk
      ((contDiff_const.add (hr.mul contDiff_const)).add (hi.mul contDiff_const)))

/-- The two second derivatives are the very two in the distributional
test, with the same factor one quarter. -/
theorem diskLevi_comp_jointDisk (F : E × ℝ × ℝ → ℝ) (z : ℂ) :
    let y := jointDisk J p v a c z
    Complex.diskLevi (F ∘ jointDisk J p v a c) z = leviTest J F v a c y.1 y.2.1 y.2.2 := by
  let y := jointDisk J p v a c z
  have first (t : ℝ) : jointDisk J p v a c (z + t) =
      (y.1 + t • v, y.2.1 + t * a, y.2.2 + t * c) := by
    simp only [y, jointDisk, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, add_zero, Prod.mk.injEq]
    exact ⟨by module, by ring, by ring⟩
  have second (t : ℝ) : jointDisk J p v a c (z + t * Complex.I) =
      (y.1 + t • J v, y.2.1 + t * (-c), y.2.2 + t * a) := by
    simp only [y, jointDisk, Complex.add_re, Complex.add_im, Complex.mul_I_re,
      Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, Prod.mk.injEq]
    exact ⟨by module, by ring, by ring⟩
  simp only [Complex.diskLevi, Function.comp_apply, first, second, leviTest, y]

/-- Rotating the disk parameter selects another constant joint direction.
The identity uses the complex structure on the real spatial chart. -/
theorem jointDisk_rotate (A : E →L[ℝ] E) (sq : ∀ v, A (A v) = -v)
    (θ : ℂ) : (fun z => jointDisk A p v a c (θ * z)) =
      jointDisk A p (θ.re • v + θ.im • A v) (θ.re * a - θ.im * c)
        (θ.re * c + θ.im * a) := by
  funext z
  simp only [jointDisk, Complex.mul_re, Complex.mul_im, map_add, map_smul, sq, Prod.mk.injEq]
  exact ⟨by module, by ring, by ring⟩

end Real

/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.CircleConverse
import RicciFlow.Analysis.Elliptic.CommutingPlanes

/-! # Reading the unnormalized plane operator on a normal axis -/

open Complex
open scoped ContDiff

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E → ℝ}

/-- The real and imaginary coordinate directions of a complex axis. -/
noncomputable def axisMap (u v : E) (z : ℂ) : E := z.re • u + z.im • v

/-- The two directions can be arbitrary real vectors. -/
theorem axisMap_contDiff (u v : E) : ContDiff ℝ ∞ (axisMap u v) :=
  (reCLM.contDiff.smul contDiff_const).add (imCLM.contDiff.smul contDiff_const)

/-- With no rescaling, restricting a normal primitive to the axis
gives the sum of the two real second derivatives divided by four. -/
theorem diskLevi_axis (ha : ContDiff ℝ ∞ A) (u v : E) :
    diskLevi (A ∘ axisMap u v) 0 = planeLaplacian u v A 0 / 4 := by
  rw [planeLaplacian_zero ha u v]
  have x : (fun t : ℝ => (A ∘ axisMap u v) (0 + t)) = fun t : ℝ => A (t • u) := by
    funext t
    simp [axisMap]
  have y : (fun t : ℝ => (A ∘ axisMap u v) (0 + t * I)) = fun t : ℝ => A (t • v) := by
    funext t
    simp [axisMap]
  rw [diskLevi, x, y]

/-- The primitive used in the volume law is a quarter of the
potential in the disk test. The dilation supplies the squared length. -/
theorem diskLevi_four_axis (ha : ContDiff ℝ ∞ A) (u v : E) (r : ℝ) :
    diskLevi (fun z => 4 * A (axisMap u v (r * z))) 0 = r ^ 2 * planeLaplacian u v A 0 := by
  let F := A ∘ axisMap u v
  let G := fun z : ℂ => F (r * z)
  have hf : ContDiff ℝ ∞ F := ha.comp (axisMap_contDiff u v)
  have hg : ContDiff ℝ ∞ G := hf.comp (contDiff_const.mul contDiff_id)
  have eq : (fun z : ℂ => 4 * A (axisMap u v (r * z))) =
      fun z => G z + G z + (G z + G z) := by
    funext z
    change 4 * G z = _
    ring
  have val : diskLevi G 0 = r ^ 2 * (planeLaplacian u v A 0 / 4) := by
    unfold G
    rw [diskLevi_scale hf, mul_zero, norm_real, Real.norm_eq_abs, sq_abs]
    exact congrArg (fun x => r ^ 2 * x) (diskLevi_axis ha u v)
  rw [eq, diskLevi_add (hg.add hg) (hg.add hg), diskLevi_add hg hg, val]
  ring

end Real

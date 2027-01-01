/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.LeviTests
import DifferentialGeometry.Analysis.Calculus.SmoothMax

/-! # The Levi form of a regularized maximum

Use the smooth maximum from DifferentialGeometry. Both real second
derivatives have the same convex weights, evaluated at the base point.
-/

open Set
open scoped ContDiff

namespace Real

private theorem second_max {ε : ℝ} (he : 0 < ε) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    let t := deriv (fun z => smoothMax ε z 0) (f 0 - g 0)
    t * deriv (deriv f) 0 + (1 - t) * deriv (deriv g) 0 ≤
      deriv (deriv (fun r => smoothMax ε (f r) (g r))) 0 := by
  let P := fun z => smoothMax ε z 0
  let u := fun r => f r - g r
  have hp : ContDiff ℝ ∞ P := (smoothMax.contDiff ε).comp (contDiff_id.prodMk contDiff_const)
  have hu : ContDiff ℝ ∞ u := hf.sub hg
  have cv : ConvexOn ℝ univ P :=
    smoothMax.comp_convexOn he (convexOn_id convex_univ) (convexOn_const 0 convex_univ)
  have inc : Monotone (deriv P) := fun x y hxy =>
    cv.monotoneOn_deriv (fun t _ => hp.differentiable (by simp) t)
      (mem_univ x) (mem_univ y) hxy
  have id : (fun r => smoothMax ε (f r) (g r)) = fun r => P (u r) + g r := by
    funext r
    unfold P u
    rw [← smoothMax.add_right, sub_add_cancel, zero_add]
  have df (r : ℝ) := (hf.differentiable (by simp) r).hasDerivAt
  have dg (r : ℝ) := (hg.differentiable (by simp) r).hasDerivAt
  have du (r : ℝ) : HasDerivAt u (deriv f r - deriv g r) r := (df r).fun_sub (dg r)
  have d : deriv (fun r => P (u r) + g r) =
      fun r => deriv P (u r) * (deriv f r - deriv g r) + deriv g r := by
    funext r
    exact ((((hp.differentiable (by simp) (u r)).hasDerivAt.comp r (du r))).fun_add
      (dg r)).deriv
  have df' := ((hf.deriv' (n := ∞)).differentiable (by simp) 0).hasDerivAt
  have dg' := ((hg.deriv' (n := ∞)).differentiable (by simp) 0).hasDerivAt
  have dp := ((hp.deriv' (n := ∞)).differentiable (by simp) (u 0)).hasDerivAt.comp 0 (du 0)
  have d₂ : HasDerivAt
      (fun r => deriv P (u r) * (deriv f r - deriv g r) + deriv g r)
      (deriv (deriv P) (u 0) * (deriv f 0 - deriv g 0) * (deriv f 0 - deriv g 0) +
        deriv P (u 0) * (deriv (deriv f) 0 - deriv (deriv g) 0) + deriv (deriv g) 0) 0 :=
    (dp.fun_mul (df'.fun_sub dg')).fun_add dg'
  rw [id, d, d₂.deriv]
  change deriv P (u 0) * _ + (1 - deriv P (u 0)) * _ ≤ _
  linarith [mul_nonneg (inc.deriv_nonneg (x := u 0)) (sq_nonneg (deriv f 0 - deriv g 0))]

/-- A common lower bound on two Levi forms survives regularized maximum.
In particular any shared spatial background can be kept on the other side. -/
theorem leviTest_smoothMax {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε : ℝ} (he : 0 < ε) (J : E → E) {f g : E × ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : E) (a c : ℝ) (x : E) (r q : ℝ)
    {B : ℝ} (bf : B ≤ leviTest J f v a c x r q) (bg : B ≤ leviTest J g v a c x r q) :
    B ≤ leviTest J (fun p => smoothMax ε (f p) (g p)) v a c x r q := by
  have line (w : E) (s t : ℝ) :
      ContDiff ℝ ∞ (fun z : ℝ => (x + z • w, r + z * s, q + z * t)) := by fun_prop
  have one := second_max he (hf.comp (line v a c)) (hg.comp (line v a c))
  have two := second_max he (hf.comp (line (J v) (-c) a)) (hg.comp (line (J v) (-c) a))
  let t := deriv (fun z => smoothMax ε z 0) (f (x, r, q) - g (x, r, q))
  have ht : t ∈ Icc (0 : ℝ) 1 := smoothMax.deriv_left_mem_Icc _ _ _
  have interp : B ≤ t * leviTest J f v a c x r q + (1 - t) * leviTest J g v a c x r q := by
    linarith [mul_le_mul_of_nonneg_left bf ht.1,
      mul_le_mul_of_nonneg_left bg (sub_nonneg.mpr ht.2)]
  apply interp.trans
  unfold leviTest t
  simp only [Function.comp_def, zero_smul, zero_mul, add_zero] at one two
  linarith only [one, two]

end Real

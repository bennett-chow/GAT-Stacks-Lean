import IndexTheory.SpinCIndex.RadialGauge

/-!
# Trace-free curvature in a radial graded connection frame

The real complex supertrace of a connection one-form is closed when the same
curvature has zero trace and the trace kills its connection commutators.
Radial gauge then forces the connection trace to vanish as a field. This
avoids assuming a stronger group-valued description of the radial frame.
The Cartan curvature equation and original grading comparisons remain explicit.
-/

noncomputable section
open Set

namespace IndexTheory.SpinCIndex

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

/-- The actual Cartan equation, trace-free curvature, vanishing traced
commutators, and radial gauge imply fieldwise trace cancellation. -/
theorem trace_radial_connection_eq_zero
    (τ : A →L[ℝ] ℝ) (a : E → E →L[ℝ] A) (Ω : E → E → E → A)
    {U : Set E} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U)
    (ha : ContDiffOn ℝ 1 a U) (hrad : ∀ y ∈ U, a y y = 0)
    (hCartan : ∀ y ∈ U, ∀ X Y,
      Ω y X Y = (fderiv ℝ a y X Y - fderiv ℝ a y Y X) +
        (a y X * a y Y - a y Y * a y X))
    (hΩ : ∀ y ∈ U, ∀ X Y, τ (Ω y X Y) = 0)
    (hcomm : ∀ y ∈ U, ∀ X Y, τ (a y X * a y Y - a y Y * a y X) = 0)
    {x : E} (hx : x ∈ U) : τ.comp (a x) = 0 := by
  let T : (E →L[ℝ] A) →L[ℝ] E →L[ℝ] ℝ := ContinuousLinearMap.compL ℝ E A ℝ τ
  let b : E → E →L[ℝ] ℝ := fun y => τ.comp (a y)
  have hb : ContDiffOn ℝ 1 b U := T.contDiff.comp_contDiffOn ha
  have hr (y : E) (hy : y ∈ U) : b y y = 0 := by
    change τ (a y y) = 0
    rw [hrad y hy, map_zero]
  have hclosed (y : E) (hy : y ∈ U) (X Y : E) :
      fderiv ℝ b y X Y = fderiv ℝ b y Y X := by
    have hd := (T.hasFDerivAt.comp y
      ((ha.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
    change fderiv ℝ b y = T.comp (fderiv ℝ a y) at hd
    rw [hd]
    change τ (fderiv ℝ a y X Y) = τ (fderiv ℝ a y Y X)
    have hc := hΩ y hy X Y
    rw [hCartan y hy X Y, map_add, map_sub, hcomm y hy X Y, add_zero] at hc
    exact sub_eq_zero.mp hc
  exact radial_closed_oneForm_eq_zero hU hstar hb hr hclosed hx

end IndexTheory.SpinCIndex

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.SmoothTransition
import DifferentialGeometry.Geometry.Operator.HessianComposition

/-! Smooth convex positive parts for finite local patching, and intrinsic
Hessian linearity. These are gluing ingredients; no full exhaustion theorem
from merely continuous supported data is asserted here. -/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- The intrinsic Hessian is additive on smooth functions. -/
theorem hessFun_add_of_contMDiff (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (x : M) (v w : TangentSpace I x) :
    hessFun g (fun y => f y + h y) x v w =
      hessFun g f x v w + hessFun g h x v w := by
  have hgrad : (fun y => gradFun g (fun z => f z + h z) y) =
      (fun y => gradFun g f y + gradFun g h y) := by
    funext y
    exact Connection.gradFun_add g (hf.mdifferentiable (by simp) y)
      (hh.mdifferentiable (by simp) y)
  have hadd := (LeviCivita g).isCovariantDerivativeOnUniv.add
    ((gradFun_contMDiff_total g hf).mdifferentiable (by simp) x)
    ((gradFun_contMDiff_total g hh).mdifferentiable (by simp) x)
  calc
    _ = g.inner x ((LeviCivita g).toFun
        (fun y => gradFun g (fun z => f z + h z) y) x v) w :=
      hessFun_eq_cov_grad g (hf.add hh) x v w
    _ = g.inner x ((LeviCivita g).toFun (gradFun g f) x v) w +
        g.inner x ((LeviCivita g).toFun (gradFun g h) x v) w := by
      rw [hgrad]
      have hc := congrArg (fun L => L v) hadd
      change g.inner x ((LeviCivita g).toFun (gradFun g f + gradFun g h) x v) w = _
      have hi := congrArg (fun z => g.inner x z w) hc
      simpa only [add_apply, map_add] using hi
    _ = _ := by
      rw [← hessFun_eq_cov_grad g hf, ← hessFun_eq_cov_grad g hh]

/-- The intrinsic Hessian respects subtraction of smooth functions. -/
theorem hessFun_sub_of_contMDiff (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (x : M) (v w : TangentSpace I x) :
    hessFun g (fun y => f y - h y) x v w =
      hessFun g f x v w - hessFun g h x v w := by
  have hn : hessFun g (fun y => -h y) x v w = -hessFun g h x v w := by
    have heq : (fun y => -h y) = (-1 : ℝ) • h := by funext y; simp
    rw [heq, hessFun_smul]
    simp
  calc
    _ = hessFun g (fun y => f y + -h y) x v w := by rfl
    _ = hessFun g f x v w + hessFun g (fun y => -h y) x v w :=
      hessFun_add_of_contMDiff g hf hh.neg x v w
    _ = _ := by rw [hn]; ring

/-- A smooth convex positive part, flat on the nonpositive half-line. -/
def smoothConvexPositivePart (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.smoothTransition s

private theorem positivePart_hasDerivAt (t : ℝ) :
    HasDerivAt smoothConvexPositivePart (Real.smoothTransition t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (Real.smoothTransition.continuous.intervalIntegrable 0 t)
    Real.smoothTransition.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    Real.smoothTransition.continuousAt

/-- Its first derivative is the fixed monotone smooth transition. -/
theorem smoothConvexPositivePart_deriv :
    deriv smoothConvexPositivePart = Real.smoothTransition := by
  funext t
  exact (positivePart_hasDerivAt t).deriv

/-- The positive-part cutoff is globally smooth. -/
theorem smoothConvexPositivePart_contDiff : ContDiff ℝ ∞ smoothConvexPositivePart := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t => (positivePart_hasDerivAt t).differentiableAt, ?_⟩
  rw [smoothConvexPositivePart_deriv]
  exact Real.smoothTransition.contDiff

/-- The scalar cutoff is convex. -/
theorem smoothConvexPositivePart_convex :
    ConvexOn ℝ univ smoothConvexPositivePart := by
  apply Monotone.convexOn_univ_of_deriv
    (smoothConvexPositivePart_contDiff.differentiable (by simp))
  rw [smoothConvexPositivePart_deriv]
  exact Real.smoothTransition.monotone

/-- It vanishes identically on the nonpositive half-line. -/
theorem smoothConvexPositivePart_eq_zero {t : ℝ} (ht : t ≤ 0) :
    smoothConvexPositivePart t = 0 := by
  unfold smoothConvexPositivePart
  calc
    _ = ∫ _s in (0 : ℝ)..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_ge ht] at hs
      exact Real.smoothTransition.zero_of_nonpos hs.2
    _ = 0 := by simp

/-- The positive part is strictly positive exactly where it is active. -/
theorem smoothConvexPositivePart_pos {t : ℝ} (ht : 0 < t) :
    0 < smoothConvexPositivePart t := by
  apply intervalIntegral.integral_pos ht Real.smoothTransition.continuous.continuousOn
    (fun s _ => Real.smoothTransition.nonneg s)
  exact ⟨t, ⟨ht.le, le_rfl⟩, Real.smoothTransition.pos_of_pos ht⟩

/-- The cutoff is nonnegative everywhere. -/
theorem smoothConvexPositivePart_nonneg (t : ℝ) : 0 ≤ smoothConvexPositivePart t := by
  by_cases ht : 0 < t
  · exact (smoothConvexPositivePart_pos ht).le
  · rw [smoothConvexPositivePart_eq_zero (not_lt.mp ht)]

/-- The active region is exactly the positive half-line. -/
theorem smoothConvexPositivePart_pos_iff {t : ℝ} :
    0 < smoothConvexPositivePart t ↔ 0 < t := by
  constructor
  · intro h
    by_contra ht
    rw [smoothConvexPositivePart_eq_zero (not_lt.mp ht)] at h
    exact (lt_irrefl 0) h
  · exact smoothConvexPositivePart_pos

private theorem transition_deriv_eq_zero {t : ℝ} (ht : t ≤ 0) :
    deriv Real.smoothTransition t = 0 := by
  have hmin : IsLocalMin Real.smoothTransition t :=
    Filter.Eventually.of_forall fun s => by
      rw [Real.smoothTransition.zero_of_nonpos ht]
      exact Real.smoothTransition.nonneg s
  exact hmin.deriv_eq_zero

/-- Convex positive-part composition has nonnegative actual covariant Hessian
when the input has nonnegative Hessian only on its active region. -/
theorem hessFun_smoothConvexPositivePart_nonneg
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) (v : TangentSpace I x)
    (hactive : 0 < f x → 0 ≤ hessFun g f x v v) :
    0 ≤ hessFun g (fun y => smoothConvexPositivePart (f y)) x v v := by
  rw [hessFun_comp g smoothConvexPositivePart_contDiff hf,
    smoothConvexPositivePart_deriv]
  by_cases hx : 0 < f x
  · have hsecond : 0 ≤ deriv Real.smoothTransition (f x) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have hcorrection := mul_nonneg hsecond (sq_nonneg (mvfderiv I f x v))
    have hweighted := mul_nonneg (Real.smoothTransition.nonneg (f x)) (hactive hx)
    nlinarith
  · rw [Real.smoothTransition.zero_of_nonpos (not_lt.mp hx),
      transition_deriv_eq_zero (not_lt.mp hx)]
    simp

/-- Positive Hessian is retained wherever the positive-part cutoff is active. -/
theorem hessFun_smoothConvexPositivePart_pos
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) (v : TangentSpace I x)
    (hx : 0 < f x) (hH : 0 < hessFun g f x v v) :
    0 < hessFun g (fun y => smoothConvexPositivePart (f y)) x v v := by
  rw [hessFun_comp g smoothConvexPositivePart_contDiff hf,
    smoothConvexPositivePart_deriv]
  have hsecond : 0 ≤ deriv Real.smoothTransition (f x) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hcorrection := mul_nonneg hsecond (sq_nonneg (mvfderiv I f x v))
  have hweighted := mul_pos (Real.smoothTransition.pos_of_pos hx) hH
  nlinarith

end RicciFlow.VolumeDichotomy

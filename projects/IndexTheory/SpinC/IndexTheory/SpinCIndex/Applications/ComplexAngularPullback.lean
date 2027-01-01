import IndexTheory.SpinCIndex.Applications.CotangentExterior
import IndexTheory.SpinCIndex.Applications.ComplexAngularCovector

/-! Actual exterior differentiation of the logarithmic angular pullback. The second derivatives cancel by the pinned general pullback theorem; no logarithm branch is chosen. -/

noncomputable section
open scoped ContDiff
namespace IndexTheory.SpinCIndex.ComplexAngularPullback
open CotangentExterior ComplexAngularCovector
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem angularPullback_exterior_zero {f : V → ℂ} {x : V}
    (hf : ContDiffAt ℝ ∞ f x) (hx : f x ≠ 0) (X Y : V) :
    fderiv ℝ (fun y => (angularCovector (f y)).comp (fderiv ℝ f y)) x X Y -
      fderiv ℝ (fun y => (angularCovector (f y)).comp (fderiv ℝ f y)) x Y X = 0 := by
  rw [alternatingDerivative_pullback ((angularCovector_contDiffAt hx).differentiableAt (by simp)) hf]
  exact angularCovector_exterior_zero hx _ _

/-- The real exterior derivative commutes with a fixed real linear map on coefficients. -/
theorem alternatingDerivative_postcomp
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : W →L[ℝ] ℝ) {b : V → V →L[ℝ] W} {x : V}
    (hb : DifferentiableAt ℝ b x) (X Y : V) :
    fderiv ℝ (fun y => L.comp (b y)) x X Y -
      fderiv ℝ (fun y => L.comp (b y)) x Y X =
      L (fderiv ℝ b x X Y - fderiv ℝ b x Y X) := by
  have h := ((hasFDerivAt_const L x).clm_comp hb.hasFDerivAt).fderiv
  rw [h]
  simp

/-- Only the supplied connection term contributes to the local angular curvature. -/
theorem angularConnection_exterior
    {f : V → ℂ} {b : V → V →L[ℝ] ℂ} {x : V}
    (hf : ContDiffAt ℝ ∞ f x) (hx : f x ≠ 0)
    (hb : DifferentiableAt ℝ b x) (X Y : V) :
    fderiv ℝ (fun y => (angularCovector (f y)).comp (fderiv ℝ f y) +
      ((-1 / (2 * Real.pi)) • Complex.imCLM).comp (b y)) x X Y -
    fderiv ℝ (fun y => (angularCovector (f y)).comp (fderiv ℝ f y) +
      ((-1 / (2 * Real.pi)) • Complex.imCLM).comp (b y)) x Y X =
      (-1 / (2 * Real.pi)) * (fderiv ℝ b x X Y - fderiv ℝ b x Y X).im := by
  have ha : DifferentiableAt ℝ (fun y => (angularCovector (f y)).comp (fderiv ℝ f y)) x :=
    (((angularCovector_contDiffAt hx).comp x hf).clm_comp
      (hf.fderiv_right (by simp))).differentiableAt (by simp)
  have hc := (hasFDerivAt_const ((-1 / (2 * Real.pi)) • Complex.imCLM) x).clm_comp hb.hasFDerivAt
  have hd := (ha.hasFDerivAt.add hc).fderiv
  change fderiv ℝ (fun y => (angularCovector (f y)).comp (fderiv ℝ f y) +
    ((-1 / (2 * Real.pi)) • Complex.imCLM).comp (b y)) x = _ at hd
  rw [hd]
  have hz := angularPullback_exterior_zero hf hx X Y
  have hr := alternatingDerivative_postcomp ((-1 / (2 * Real.pi)) • Complex.imCLM) hb X Y
  rw [hc.fderiv] at hr
  simp only [add_apply] at *
  change _ = _ at hr
  change _ = _ at hz
  change _ + _ - (_ + _) = _
  change _ = (-1 / (2 * Real.pi)) * (fderiv ℝ b x X Y - fderiv ℝ b x Y X).im at hr
  linarith

end IndexTheory.SpinCIndex.ComplexAngularPullback

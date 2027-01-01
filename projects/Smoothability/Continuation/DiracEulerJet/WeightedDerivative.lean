import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Module

/-! Removing a scalar transport weight from the original first-order equation. -/
noncomputable section
open Filter
open scoped Topology
variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A scalar transport equation cancels the corresponding scalar zeroth-order term
in the derivative of the weighted section. No nonzero weight is required for this identity. -/
theorem fderiv_smul_add_of_weight_equation {q : V → ℝ} {u : V → F} {x : V}
    (hq : DifferentiableAt ℝ q x) (hu : DifferentiableAt ℝ u x)
    (X : V) (a c : ℝ) (hweight : fderiv ℝ q x X + a * q x = 0) :
    fderiv ℝ (fun y => q y • u y) x X + (c + a) • (q x • u x) =
      q x • (fderiv ℝ u x X + c • u x) := by
  have hd := congrArg (fun T : V →L[ℝ] F => T X) (hq.hasFDerivAt.smul hu.hasFDerivAt).fderiv
  have hw : fderiv ℝ q x X = -a * q x := by linarith
  change fderiv ℝ (q • u) x X + (c + a) • (q x • u x) = _
  rw [hd]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, hw]
  module

/-- Dividing a section by a nonzero scalar transport weight gives the normalized
first-order operator, with the source divided by the same weight. -/
theorem fderiv_inv_smul_add_of_weight_equation {q : V → ℝ} {b : V → F} {x : V}
    (hq : DifferentiableAt ℝ q x) (hb : DifferentiableAt ℝ b x) (hne : q x ≠ 0)
    (X : V) (a c : ℝ) (hweight : fderiv ℝ q x X + a * q x = 0) :
    fderiv ℝ (fun y => (q y)⁻¹ • b y) x X + c • ((q x)⁻¹ • b x) =
      (q x)⁻¹ • (fderiv ℝ b x X + (c + a) • b x) := by
  let u := fun y => (q y)⁻¹ • b y
  have hu : DifferentiableAt ℝ u x := (hq.inv hne).smul hb
  have heq : (fun y => q y • u y) =ᶠ[𝓝 x] b := by
    filter_upwards [hq.continuousAt.eventually_ne hne] with y hy
    simp only [u, smul_smul, mul_inv_cancel₀ hy, one_smul]
  have h := fderiv_smul_add_of_weight_equation hq hu X a c hweight
  have hv : q x • u x = b x := heq.self_of_nhds
  rw [heq.fderiv_eq, hv] at h
  have hc := congrArg (fun z : F => (q x)⁻¹ • z) h.symm
  simpa only [u, smul_smul, inv_mul_cancel₀ hne, one_smul] using hc

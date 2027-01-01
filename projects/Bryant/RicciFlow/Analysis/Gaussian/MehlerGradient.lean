/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.MehlerGenerator
import RicciFlow.Analysis.Gaussian.MehlerFisher
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! # Canonical gradient form of the Mehler and Fisher identities -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace
namespace RicciFlow.Analysis.Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual Riesz gradient commutes with the same Mehler operator. -/
theorem gradient_mehler {h : E → ℝ} (hh : ContDiff ℝ 1 h)
    {B D : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D)
    (t : ℝ) (x : E) :
    gradient (mehler h t) x = Real.exp (-t) • mehler (gradient h) t x := by
  let L := (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hi := integrable_mehler_integrand (h := fderiv ℝ h)
    (hh.continuous_fderiv (by simp)) hD t x
  rw [gradient, fderiv_mehler hh hB hD, map_smul]
  congr 1
  exact (L.integral_comp_comm hi).symm

omit [MeasurableSpace E] [BorelSpace E] in
/-- The differential-norm Fisher density is exactly the canonical gradient energy. -/
theorem fisherDensity_eq_gradient (h : E → ℝ) (x : E) :
    fisherDensity h x = ‖gradient h x‖ ^ 2 / h x := by
  simp [fisherDensity, gradient]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The actual generator has the usual Euclidean Laplacian-minus-drift form. -/
theorem ornsteinUhlenbeck_eq_laplacian_sub_inner_gradient (h : E → ℝ) (x : E) :
    ornsteinUhlenbeck h x = Laplacian.laplacian h x - ⟪x, gradient h x⟫ := by
  simp [ornsteinUhlenbeck, inner_gradient_right]

end RicciFlow.Analysis.Gaussian

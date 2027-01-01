/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.RegularMassChart
import RicciFlow.Analysis.Elliptic.NormalAxis
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # The vertical coordinate in a holomorphic normal chart

The derivative of the lifted coordinate in the kth direction is a
holomorphic function on every coordinate line, including the transverse
lines. Real differentiation on the kth line reads the same derivative.
-/

open Filter Complex
open scoped Topology ContDiff

namespace MeasureTheory.RegularMassChart

variable {n : ℕ} {φ : (Fin n → ℂ) → ℂ}

/-- The real and imaginary axis maps give the complex coordinate line. -/
theorem axisMap_eq_smul (i : Fin n) (z : ℂ) :
    Real.axisMap (realAxis i) (imagAxis i) z = z • realAxis i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [Real.axisMap, realAxis, imagAxis, real_smul, re_add_im]
  simp [Real.axisMap, realAxis, imagAxis, Pi.single_eq_of_ne h]

/-- The coordinate vector field can be tested along any coordinate line. -/
theorem analytic_coordinate_derivative (ha : AnalyticAt ℂ φ 0) (i k : Fin n) :
    AnalyticAt ℂ (fun z : ℂ => fderiv ℂ φ (z • realAxis i) (realAxis k)) 0 := by
  let L := ContinuousLinearMap.toSpanSingleton ℂ (realAxis i)
  have h := ((ContinuousLinearMap.apply ℂ ℂ (realAxis k)).analyticAt _).comp ha.fderiv
  have hz : L 0 = 0 := map_zero L
  exact (show AnalyticAt ℂ _ (L 0) from hz.symm ▸ h).comp (L.analyticAt 0)

/-- Dilation by a real number multiplies both components of the
derivative by that number, and preserves the Cauchy–Riemann equation. -/
theorem coordinate_lift_derivative (ha : AnalyticAt ℂ φ 0) (k : Fin n) (r : ℝ) :
    let ψ := fun z : ℂ => φ ((r • z) • realAxis k)
    (∀ᶠ z in 𝓝 (0 : ℂ), fderiv ℝ ψ z I = I * fderiv ℝ ψ z 1) ∧
      fderiv ℝ ψ 0 1 = r • fderiv ℂ φ 0 (realAxis k) := by
  let L := ContinuousLinearMap.toSpanSingleton ℂ (realAxis k)
  let ψ := φ ∘ L
  have hz : L 0 = 0 := map_zero L
  have c : AnalyticAt ℂ ψ 0 :=
    (show AnalyticAt ℂ φ (L 0) by rwa [hz]).comp (L.analyticAt _)
  have diff := (show AnalyticAt ℂ φ (L 0) by rwa [hz]).differentiableAt.hasFDerivAt
  have eq : fderiv ℝ ψ 0 1 = fderiv ℂ φ 0 (realAxis k) := by
    rw [((diff.comp 0 L.hasFDerivAt).restrictScalars ℝ).fderiv]
    simp [L]
  change (∀ᶠ z in 𝓝 (0 : ℂ), fderiv ℝ (fun w => ψ (r • w)) z I =
    I * fderiv ℝ (fun w => ψ (r • w)) z 1) ∧
      fderiv ℝ (fun w => ψ (r • w)) 0 1 = _
  constructor
  · have scale : Tendsto (fun z : ℂ => r • z) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun z : ℂ => r • z) by fun_prop).tendsto 0
    filter_upwards [scale.eventually c.eventually_analyticAt] with z h
    rw [fderiv_comp_smul, _root_.smul_apply, _root_.smul_apply,
      (h.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    change r • fderiv ℂ ψ (r • z) I = I * (r • fderiv ℂ ψ (r • z) 1)
    rw [show fderiv ℂ ψ (r • z) I = I * fderiv ℂ ψ (r • z) 1 by
      simp, mul_smul_comm]
  rw [fderiv_comp_smul, smul_zero, _root_.smul_apply, eq]

end MeasureTheory.RegularMassChart

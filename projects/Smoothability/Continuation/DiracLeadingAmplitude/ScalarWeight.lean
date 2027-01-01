import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp

/-! Differentiating the positive reciprocal square root with the original manifold derivative. -/

noncomputable section

open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The reciprocal square-root derivative at a positive scalar value, evaluated on any
original tangent vector. No completeness, finite dimension or global regularity is needed. -/
theorem mvfderiv_inv_sqrt_apply {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hpos : 0 < f x) (v : TangentSpace I x) :
    mvfderiv I (fun y => (Real.sqrt (f y))⁻¹) x v =
      -(mvfderiv I f x v / (2 * f x)) * (Real.sqrt (f x))⁻¹ := by
  have hs : Real.sqrt (f x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hφ : HasDerivAt (fun r : ℝ => (Real.sqrt r)⁻¹)
      (-(1 / (2 * Real.sqrt (f x))) / Real.sqrt (f x) ^ 2) (f x) := by
    simpa only [Pi.inv_apply] using! (Real.hasDerivAt_sqrt hpos.ne').inv hs
  have h := TauCeti.mvfderiv_comp_apply_of_differentiableAt hφ.differentiableAt hf v
  rw [hφ.hasFDerivAt.fderiv] at h
  change mvfderiv I (fun y => (Real.sqrt (f y))⁻¹) x v =
    mvfderiv I f x v * (-(1 / (2 * Real.sqrt (f x))) / Real.sqrt (f x) ^ 2) at h
  rw [h, Real.sq_sqrt hpos.le]
  field_simp

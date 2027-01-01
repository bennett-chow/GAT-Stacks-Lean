/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.Transplant
import RicciFlow.CheegerNaber2015.PoissonHessian.CoordinateCalculus

/-! Uniform intrinsic first and second derivatives of compactly supported transplanted functions. -/
noncomputable section
open Manifold Metric Set Filter Function
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Connection Geometry.Operator Geometry.Curvature
open Tensor0SBundle PoissonHessian
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M}
  {o : M} {r m L : ℝ} {φ : OpenPartialHomeomorph (Coordinates n) M}
local notation "E" => Coordinates n

/-- The lower metric bound alone bounds the invariant gradient in terms of the
ordinary chart derivative. -/
theorem IsEllipticChart.sqrt_normGradSq_le_chart (h : IsEllipticChart g m L o r φ)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f) (z : coordinateBall n r) :
    Real.sqrt (normGradSqFun g f (φ z)) ≤ ‖fderiv ℝ (f ∘ φ) (z : E)‖ / m := by
  let q := h.chart.coordinateMetric
  let U := fun y : coordinateBall n r => f (φ y)
  let v : E := gradFun q U z
  let A := fderiv ℝ (f ∘ φ) (z : E)
  have hlo := h.ellipticity.lower z z.property v
  rw [← h.chart.coordinateMetric_inner] at hlo
  change m ^ 2 * ‖v‖ ^ 2 ≤ normGradSqFun q U z at hlo
  have hU : MDifferentiableAt (𝓡 n) 𝓘(ℝ) (f ∘ φ) (z : E) :=
    ((hf.contMDiffAt.comp _
      (h.chart.smooth.contMDiffAt (isOpen_ball.mem_nhds z.property))).mdifferentiableAt (by simp))
  have he : normGradSqFun q U z = A v := by
    rw [normGradSqFun_def, inner_gradFun]
    change mfderiv (𝓡 n) 𝓘(ℝ) ((f ∘ φ) ∘ Subtype.val) z v = _
    rw [mfderiv_comp z hU ((contMDiff_subtype_val (I := 𝓡 n) (U := coordinateBall n r)
      (n := ∞)).mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply,
      mfderiv_subtype_val_apply]
    rw [mfderiv_eq_fderiv]
    rfl
  have hup : normGradSqFun q U z ≤ ‖A‖ * ‖v‖ :=
    he ▸ (le_abs_self _).trans (A.le_opNorm v)
  let a := Real.sqrt (normGradSqFun q U z)
  have ha : a ^ 2 = normGradSqFun q U z := Real.sq_sqrt (normGradSqFun_nonneg _ _ _)
  have hm := h.ellipticity.lower_pos
  have hle : m * ‖v‖ ≤ a := by
    nlinarith [Real.sqrt_nonneg (normGradSqFun q U z), sq_nonneg (m * ‖v‖ + a)]
  rw [← h.chart.normGradSq_param z (hf.mdifferentiableAt (by simp))]
  change a ≤ ‖A‖ / m
  apply (le_div_iff₀ hm).mpr
  by_cases hz : a = 0
  · simp [hz]
  have hpos : 0 < a := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
  exact le_of_mul_le_mul_left (a := a) (by
    nlinarith [mul_le_mul_of_nonneg_left hle (norm_nonneg A),
      mul_le_mul_of_nonneg_left hup hm.le]) hpos

end DifferentialGeometry.HarmonicRadius

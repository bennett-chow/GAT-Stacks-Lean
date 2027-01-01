import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-! The outward derivative of a nonnegative function on its positive superlevel. -/

noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
open Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- At a positive level of q, the outward normal to the sublevel of −q²
pairs with ∇q as −|∇q|. The zero-gradient convention is consistent as well. -/
theorem normalDerivative_neg_sq (g : SmoothRiemannianMetric I M) {q : M → ℝ} {x : M}
    (hq : MDifferentiableAt I 𝓘(ℝ, ℝ) q x) (hx : 0 < q x) :
    let f := fun y => -(q y ^ 2)
    (Real.sqrt (normGradSqFun g f x))⁻¹ * mvfderiv I f x (gradientFun g q x) =
      -Real.sqrt (normGradSqFun g q x) := by
  intro f
  let c := 2 * q x
  let v := gradientFun g q x
  let z := normGradSqFun g q x
  have hc : 0 < c := mul_pos two_pos hx
  have hz : 0 ≤ z := normGradSqFun_nonneg g q x
  have hg : gradientFun g f x = (-c) • v := by
    change gradientFun g (-(fun y => q y ^ 2)) x = _
    rw [gradientFun_neg g (f := fun y => q y ^ 2) (hq.pow 2), gradientFun_pow g 1 hq]
    simp [c, v]
  have hnum : mvfderiv I f x v = -c * z := by
    rw [← inner_gradientFun g f x v, hg]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rfl
  have hden : normGradSqFun g f x = c ^ 2 * z := by
    change g.inner x (gradientFun g f x) (gradientFun g f x) = _
    rw [hg]
    simp only [map_smul, smul_apply, smul_eq_mul]
    change -c * (-c * z) = c ^ 2 * z
    ring
  change (Real.sqrt (normGradSqFun g f x))⁻¹ * mvfderiv I f x v = -Real.sqrt z
  rw [hnum, hden, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  by_cases h0 : z = 0
  · simp [h0]
  · have hs := (Real.sqrt_pos.mpr (lt_of_le_of_ne hz (Ne.symm h0))).ne'
    field_simp [hc.ne', hs]
    nlinarith [Real.sq_sqrt hz]

end DifferentialGeometry

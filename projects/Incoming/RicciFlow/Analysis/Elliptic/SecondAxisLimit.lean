/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.AffineLeviMatrix
import Mathlib.Topology.Instances.Matrix

/-! # Reading the Levi matrix from the second Fréchet derivative

The scalar chart formula uses two successive one-variable derivatives.
The limit argument gives a continuous bilinear map. We connect the two
conventions before passing to the limit.
-/

open Filter
open scoped Topology ContDiff

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {ι : Type*}

/-- The order of the two applications agrees with the outer
then the inner axis in the definition. -/
theorem axisDerivative_eq_second (hf : ContDiffAt ℝ ∞ f 0) (a b : E) :
    axisDerivative f a b = fderiv ℝ (fderiv ℝ f) 0 a b := by
  have path : HasDerivAt (fun r : ℝ => r • a) a 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const a
  have line : Tendsto (fun r : ℝ => r • a) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using path.continuousAt.tendsto
  have inn : (fun r : ℝ => deriv (fun t : ℝ => f (r • a + t • b)) 0) =ᶠ[𝓝 0]
      (fun r : ℝ => fderiv ℝ f (r • a) b) := by
    filter_upwards [line.eventually ((hf.of_le (m := 1) (by simp)).eventually (by simp))]
      with r hr
    have move : HasDerivAt (fun t : ℝ => r • a + t • b) b 0 := by
      simpa only [zero_add, one_smul, one_mul] using!
        (hasDerivAt_const (0 : ℝ) (r • a)).add ((hasDerivAt_id' (0 : ℝ)).smul_const b)
    exact (hr.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq 0 move (by simp)).deriv
  have dh := (hf.fderiv_right (m := 1) (by simp)).differentiableAt_one.hasFDerivAt
  have outer := dh.comp_hasDerivAt_of_eq 0 path (by simp)
  refine inn.deriv_eq.trans ?_
  simpa only [map_zero, add_zero, zero_add] using!
    (outer.clm_apply (hasDerivAt_const (0 : ℝ) b)).deriv

/-- Convert a real bilinear form into the complex matrix with the
same signs and factor of four as the spatial chart. -/
noncomputable def matrixOfSecond (a b : ι → E) (D : E →L[ℝ] E →L[ℝ] ℝ) :
    Matrix ι ι ℂ :=
  let H := fun v w => (D v w + D w v) / 2
  Matrix.of fun i j =>
    ((H (a i) (a j) + H (b i) (b j)) / 4 : ℝ) +
    Complex.I * ((H (a i) (b j) - H (b i) (a j)) / 4 : ℝ)

/-- Entrywise continuity also covers the imaginary off-diagonal entries. -/
theorem continuous_matrixOfSecond (a b : ι → E) : Continuous (matrixOfSecond a b) := by
  apply continuous_matrix
  intro i j
  simp only [matrixOfSecond, Matrix.of_apply]
  fun_prop

/-- Identification of the two ways to compute a Levi matrix. -/
theorem chartLevi_eq_second (hf : ContDiffAt ℝ ∞ f 0) (a b : ι → E) :
    chartLevi f a b = matrixOfSecond a b (fderiv ℝ (fderiv ℝ f) 0) := by
  simp only [chartLevi, axisHessian, axisDerivative_eq_second hf, matrixOfSecond]

end Real

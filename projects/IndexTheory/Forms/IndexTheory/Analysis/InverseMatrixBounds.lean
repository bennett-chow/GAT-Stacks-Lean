import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Uniform inverse-matrix bounds near a nonsingular reference -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Matrix.Norms.Elementwise
namespace IndexTheory
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Inversion is uniformly bounded on a sufficiently small neighborhood of
any nonsingular reference matrix. The neighborhood and bound are produced. -/
theorem exists_inverse_bound_of_near_matrix
    (A₀ : Matrix ι ι ℝ) (hA₀ : A₀.det ≠ 0) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ A : Matrix ι ι ℝ,
      ‖A - A₀‖ < ε → ∀ i j : ι, |A⁻¹ i j| ≤ C := by
  have hc : ContinuousAt (fun A : Matrix ι ι ℝ => A⁻¹) A₀ :=
    continuousAt_matrix_inv A₀ (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hA₀)
  obtain ⟨ε,hε,hbound⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  refine ⟨ε,‖A₀⁻¹‖ + 1,hε,by positivity,fun A hA i j => ?_⟩
  have hdist : ‖A⁻¹ - A₀⁻¹‖ < 1 := by
    simpa only [dist_eq_norm] using hbound (by simpa only [dist_eq_norm] using hA)
  calc
    |A⁻¹ i j| ≤ ‖A⁻¹‖ := by
      exact (norm_le_pi_norm (A⁻¹ i) j).trans (norm_le_pi_norm (A⁻¹ : Matrix ι ι ℝ) i)
    _ ≤ ‖A⁻¹ - A₀⁻¹‖ + ‖A₀⁻¹‖ := norm_le_norm_sub_add _ _
    _ ≤ ‖A₀⁻¹‖ + 1 := by linarith

/-- The Euclidean Gram matrix in any supplied finite basis supplies its own
nonsingularity premise, so nearby coefficient matrices have a uniform inverse
bound without requiring a separate spectral or inverse estimate. -/
theorem exists_inverse_bound_of_near_gram
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Module.Basis ι ℝ E) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ A : Matrix ι ι ℝ,
      ‖A - Matrix.gram ℝ b‖ < ε → ∀ i j : ι, |A⁻¹ i j| ≤ C :=
  exists_inverse_bound_of_near_matrix _
    (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr b.linearIndependent)

end IndexTheory

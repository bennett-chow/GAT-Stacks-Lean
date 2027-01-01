import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Ring

/-! # Finite-fiber Bessel bounds and integrated squared-weight summability -/

noncomputable section
open ContinuousLinearMap MeasureTheory
open scoped BigOperators InnerProductSpace

namespace IndexTheory.SpinCIndex
variable {ι 𝕜 H F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The image of an orthonormal family under a map into a finite-dimensional
fiber has square sum bounded by the fiber rank times the squared operator norm.
Only a finite subsum is used, so no separability or summability is presupposed. -/
theorem finite_sum_norm_sq_apply_le_rank (v : ι → H) (hv : Orthonormal 𝕜 v)
    (T : H →L[𝕜] F) (s : Finset ι) :
    ∑ j ∈ s, ‖T (v j)‖ ^ 2 ≤ (Module.finrank 𝕜 F : ℝ) * ‖T‖ ^ 2 := by
  classical
  let : CompleteSpace F := FiniteDimensional.complete 𝕜 F
  let c := stdOrthonormalBasis 𝕜 F
  calc
    _ = ∑ j ∈ s, ∑ k, ‖inner 𝕜 (T (v j)) (c k)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      exact (c.sum_sq_norm_inner_left (T (v j))).symm
    _ = ∑ k, ∑ j ∈ s, ‖inner 𝕜 (v j) (T.adjoint (c k))‖ ^ 2 := by
      simp_rw [← T.adjoint_inner_right]
      rw [Finset.sum_comm]
    _ ≤ ∑ k, ‖T.adjoint (c k)‖ ^ 2 :=
      Finset.sum_le_sum (fun k _ => hv.sum_inner_products_le (T.adjoint (c k)))
    _ ≤ ∑ k : Fin (Module.finrank 𝕜 F), ‖T‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (T.adjoint.le_opNorm (c k)).trans_eq (by simp [c, adjoint.norm_map])
    _ = _ := by simp

section Fibers
variable {X : Type*} [MeasurableSpace X] {B : X → Type*}
  [∀ x, NormedAddCommGroup (B x)] [∀ x, InnerProductSpace 𝕜 (B x)]
  [∀ x, FiniteDimensional 𝕜 (B x)]

/-- Integrating the finite-fiber Bessel bound proves summability of squared
weights. The sections are normalized in the original measure, and each weighted
section is the pointwise evaluation of the same Hilbert-space mode. -/
theorem summable_sq_weights_of_finiteFiber_evaluation
    (μ : Measure X) [IsFiniteMeasure μ] (v : ι → H) (hv : Orthonormal 𝕜 v)
    (ψ : ι → ∀ x, B x)
    (hψi : ∀ j, Integrable (fun x => ‖ψ j x‖ ^ 2) μ)
    (hψn : ∀ j, ∫ x, ‖ψ j x‖ ^ 2 ∂μ = 1)
    (T : ∀ x, H →L[𝕜] B x) (w : ι → ℝ)
    (hmode : ∀ j x, T x (v j) = (w j : 𝕜) • ψ j x)
    (d : ℕ) (hd : ∀ x, Module.finrank 𝕜 (B x) ≤ d)
    (A : ℝ) (hT : ∀ x, ‖T x‖ ≤ A) :
    Summable (fun j => w j ^ 2) ∧
      (∑' j, w j ^ 2) ≤ (d : ℝ) * A ^ 2 * μ.real Set.univ := by
  have hnorm (j : ι) (x : X) : ‖T x (v j)‖ ^ 2 = w j ^ 2 * ‖ψ j x‖ ^ 2 := by
    rw [hmode, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
  have hInt (j : ι) : Integrable (fun x => ‖T x (v j)‖ ^ 2) μ := by
    simpa only [hnorm] using (hψi j).const_mul (w j ^ 2)
  have hIntegral (j : ι) : (∫ x, ‖T x (v j)‖ ^ 2 ∂μ) = w j ^ 2 := by
    simp_rw [hnorm]
    rw [integral_const_mul, hψn, mul_one]
  have hbound (s : Finset ι) : ∑ j ∈ s, w j ^ 2 ≤ (d : ℝ) * A ^ 2 * μ.real Set.univ := by
    calc
      _ = ∫ x, ∑ j ∈ s, ‖T x (v j)‖ ^ 2 ∂μ := by
        rw [integral_finsetSum s (fun j _ => hInt j)]
        simp only [hIntegral]
      _ ≤ ∫ _ : X, (d : ℝ) * A ^ 2 ∂μ := by
        apply integral_mono (integrable_finsetSum s (fun j _ => hInt j)) (integrable_const _)
        intro x
        apply (finite_sum_norm_sq_apply_le_rank v hv (T x) s).trans
        have hd' : (Module.finrank 𝕜 (B x) : ℝ) ≤ d := by exact_mod_cast hd x
        exact mul_le_mul hd' (pow_le_pow_left₀ (norm_nonneg _) (hT x) 2)
          (sq_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by rw [integral_const, smul_eq_mul]; ring
  exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) hbound,
    Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hbound⟩

end Fibers

end IndexTheory.SpinCIndex

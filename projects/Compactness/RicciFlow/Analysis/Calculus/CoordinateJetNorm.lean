/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.CoordinateJetEnergy
import Mathlib.LinearAlgebra.Multilinear.Basis

/-! # Actual operator norms and coordinate jet energies -/
set_option autoImplicit false
noncomputable section
namespace RicciFlow.Analysis.Calculus
variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Exact orthonormal-basis expansion of an actual continuous multilinear form. -/
theorem multilinear_orthonormal_expansion (e : OrthonormalBasis ι ℝ E)
    (T : ContinuousMultilinearMap ℝ (fun _ : κ => E) ℝ) (m : κ → E) :
    T m = ∑ v : κ → ι, (∏ j, e.repr (m j) (v j)) * T (fun j => e (v j)) := by
  classical
  have he (j : κ) : (∑ i, e.repr (m j) i • e i) = m j := e.sum_repr _
  have h := T.toMultilinearMap.map_sum (fun j i => e.repr (m j) i • e i)
  simp_rw [he, T.toMultilinearMap.map_smul_univ, smul_eq_mul] at h
  exact h

/-- The operator norm is bounded by the sum of actual basis component sizes. -/
theorem norm_multilinear_le_sum_basis (e : OrthonormalBasis ι ℝ E)
    (T : ContinuousMultilinearMap ℝ (fun _ : κ => E) ℝ) :
    ‖T‖ ≤ ∑ v : κ → ι, |T (fun j => e (v j))| := by
  classical
  apply ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg (fun v _ => abs_nonneg _))
  intro m
  rw [multilinear_orthonormal_expansion e T m, Real.norm_eq_abs]
  calc
    _ ≤ ∑ v : κ → ι, |(∏ j, e.repr (m j) (v j)) * T (fun j => e (v j))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v : κ → ι, (∏ j, ‖m j‖) * |T (fun j => e (v j))| := by
      apply Finset.sum_le_sum
      intro v hv
      rw [abs_mul, Finset.abs_prod]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      gcongr with j
      rw [e.repr_apply_apply]
      simpa only [Real.norm_eq_abs, e.norm_eq_one, one_mul] using
        @norm_inner_le_norm ℝ E _ _ _ (e (v j)) (m j)
    _ = _ := by rw [← Finset.mul_sum, mul_comm]

/-- A dimension-and-order explicit squared operator-norm bound by actual
basis energy, sufficient for uniform higher-jet estimates. -/
theorem norm_multilinear_sq_le_card_energy (e : OrthonormalBasis ι ℝ E)
    (T : ContinuousMultilinearMap ℝ (fun _ : κ => E) ℝ) :
    ‖T‖ ^ 2 ≤ (Fintype.card (κ → ι) : ℝ) *
      ∑ v : κ → ι, T (fun j => e (v j)) ^ 2 := by
  have hs := norm_multilinear_le_sum_basis e T
  have hs0 : 0 ≤ ∑ v : κ → ι, |T (fun j => e (v j))| :=
    Finset.sum_nonneg (fun v _ => abs_nonneg _)
  have hsq := (sq_le_sq₀ (norm_nonneg T) hs0).2 hs
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : κ → ι => (1 : ℝ)) (fun v => |T (fun j => e (v j))|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, sq_abs] at hc
  exact hsq.trans hc

/-- Actual coordinate jet energy is bounded by the actual derivative norm,
with a factor depending only on dimension and order. -/
theorem coordinateJetEnergy_le_norm (e : OrthonormalBasis ι ℝ E) (k : ℕ)
    (f : E → ℝ) (x : E) :
    coordinateJetEnergy e k f x ≤ (Fintype.card ι : ℝ) ^ k * ‖iteratedFDeriv ℝ k f x‖ ^ 2 := by
  classical
  have h (v : Fin k → ι) : |coordinateJetComponent e k f v x| ≤ ‖iteratedFDeriv ℝ k f x‖ := by
    simpa only [coordinateJetComponent, Real.norm_eq_abs, e.norm_eq_one,
      Finset.prod_const_one, mul_one] using
      (iteratedFDeriv ℝ k f x).le_opNorm (fun j => e (v j))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ =>
    (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 (h v))
  simpa only [coordinateJetEnergy, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] using hs

/-- Actual derivative operator norms are controlled by the same coordinate
jet energies used in the Bernstein induction. -/
theorem norm_iteratedFDeriv_sq_le_coordinateJetEnergy (e : OrthonormalBasis ι ℝ E) (k : ℕ)
    (f : E → ℝ) (x : E) :
    ‖iteratedFDeriv ℝ k f x‖ ^ 2 ≤
      (Fintype.card ι : ℝ) ^ k * coordinateJetEnergy e k f x := by
  classical
  simpa only [coordinateJetEnergy, coordinateJetComponent, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow] using
    norm_multilinear_sq_le_card_energy e (iteratedFDeriv ℝ k f x)

end RicciFlow.Analysis.Calculus

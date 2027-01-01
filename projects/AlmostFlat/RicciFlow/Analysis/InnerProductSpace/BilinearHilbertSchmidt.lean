/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.InnerProductSpace.HilbertSchmidtNorm
import Mathlib.Tactic.Ring

/-! # The ordered Hilbert–Schmidt norm of a bilinear map

Both input slots are summed in full. In particular, an alternating tensor is
not normalized by dividing this norm by the square root of two. All operator
norms below use the original inner products.
-/

noncomputable section
namespace ContinuousLinearMap

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The ordered Hilbert–Schmidt norm of a bilinear map, using the specified
inner products and without changing the operator-norm instances. -/
def bilinearHilbertSchmidtNorm (B : E →L[ℝ] F →L[ℝ] G) : ℝ :=
  hilbertSchmidtNorm
    (((stdOrthonormalBasis ℝ F).continuousLinearMapEquiv.toContinuousLinearMap).comp B)

theorem bilinearHilbertSchmidtNorm_nonneg (B : E →L[ℝ] F →L[ℝ] G) :
    0 ≤ B.bilinearHilbertSchmidtNorm := hilbertSchmidtNorm_nonneg _

/-- The norm is independent of the orthonormal bases in both input slots. -/
theorem bilinearHilbertSchmidtNorm_sq_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ F)
    (B : E →L[ℝ] F →L[ℝ] G) :
    B.bilinearHilbertSchmidtNorm ^ 2 = ∑ i, ∑ j, ‖B (b i) (c j)‖ ^ 2 := by
  rw [bilinearHilbertSchmidtNorm, hilbertSchmidtNorm_sq_eq_sum b]
  apply Finset.sum_congr rfl
  intro i _
  change ‖(stdOrthonormalBasis ℝ F).continuousLinearMapEquiv (B (b i))‖ ^ 2 = _
  rw [← hilbertSchmidtNorm_eq_norm, hilbertSchmidtNorm_sq_eq_sum c]

/-- The full ordered coefficient norm, with no alternating-tensor normalization. -/
theorem bilinearHilbertSchmidtNorm_sq_eq_coeff_sum {ι κ τ : Type*}
    [Fintype ι] [Fintype κ] [Fintype τ]
    (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ F)
    (d : OrthonormalBasis τ ℝ G) (B : E →L[ℝ] F →L[ℝ] G) :
    B.bilinearHilbertSchmidtNorm ^ 2 =
      ∑ i, ∑ j, ∑ k, (inner ℝ (B (b i) (c j)) (d k)) ^ 2 := by
  rw [bilinearHilbertSchmidtNorm_sq_eq_sum b c]
  simp_rw [d.sum_sq_inner_left]

/-- Identification with the square root of the full ordered coefficient sum. -/
theorem bilinearHilbertSchmidtNorm_eq_sqrt_coeff_sum {ι κ τ : Type*}
    [Fintype ι] [Fintype κ] [Fintype τ]
    (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ F)
    (d : OrthonormalBasis τ ℝ G) (B : E →L[ℝ] F →L[ℝ] G) :
    B.bilinearHilbertSchmidtNorm =
      Real.sqrt (∑ i, ∑ j, ∑ k, (inner ℝ (B (b i) (c j)) (d k)) ^ 2) := by
  rw [← bilinearHilbertSchmidtNorm_sq_eq_coeff_sum b c d,
    Real.sqrt_sq (bilinearHilbertSchmidtNorm_nonneg _)]

theorem bilinearHilbertSchmidtNorm_add_le (B C : E →L[ℝ] F →L[ℝ] G) :
    (B + C).bilinearHilbertSchmidtNorm ≤
      B.bilinearHilbertSchmidtNorm + C.bilinearHilbertSchmidtNorm := by
  unfold bilinearHilbertSchmidtNorm
  rw [comp_add]
  exact hilbertSchmidtNorm_add_le _ _

theorem bilinearHilbertSchmidtNorm_flip (B : E →L[ℝ] F →L[ℝ] G) :
    B.flip.bilinearHilbertSchmidtNorm = B.bilinearHilbertSchmidtNorm := by
  apply (sq_eq_sq₀ (bilinearHilbertSchmidtNorm_nonneg _)
    (bilinearHilbertSchmidtNorm_nonneg _)).mp
  rw [bilinearHilbertSchmidtNorm_sq_eq_sum (stdOrthonormalBasis ℝ F)
      (stdOrthonormalBasis ℝ E),
    bilinearHilbertSchmidtNorm_sq_eq_sum (stdOrthonormalBasis ℝ E)
      (stdOrthonormalBasis ℝ F)]
  exact Finset.sum_comm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Output transport is controlled by the operator norm, without a dimension factor. -/
theorem bilinearHilbertSchmidtNorm_postcomp_le (L : G →L[ℝ] H)
    (B : E →L[ℝ] F →L[ℝ] G) :
    ((compL ℝ F G H L).comp B).bilinearHilbertSchmidtNorm ≤
      ‖L‖ * B.bilinearHilbertSchmidtNorm := by
  apply (sq_le_sq₀ (bilinearHilbertSchmidtNorm_nonneg _)
    (mul_nonneg (norm_nonneg _) (bilinearHilbertSchmidtNorm_nonneg _))).mp
  rw [mul_pow, bilinearHilbertSchmidtNorm_sq_eq_sum (stdOrthonormalBasis ℝ E)
      (stdOrthonormalBasis ℝ F),
    bilinearHilbertSchmidtNorm_sq_eq_sum (stdOrthonormalBasis ℝ E)
      (stdOrthonormalBasis ℝ F), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  simpa only [comp_apply, compL_apply, mul_pow] using
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (L.le_opNorm (B _ _))

variable [FiniteDimensional ℝ G]

/-- Sharp first-slot transport, with respect to the original input norms. -/
theorem bilinearHilbertSchmidtNorm_comp_le [FiniteDimensional ℝ H]
    (B : E →L[ℝ] F →L[ℝ] G) (R : H →L[ℝ] E) :
    (B.comp R).bilinearHilbertSchmidtNorm ≤ B.bilinearHilbertSchmidtNorm * ‖R‖ := by
  unfold bilinearHilbertSchmidtNorm
  rw [← comp_assoc]
  exact hilbertSchmidtNorm_comp_le_right _ _

/-- Sharp simultaneous transport of the two input slots. -/
theorem bilinearHilbertSchmidtNorm_bilinearComp_le
    {E' F' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    [FiniteDimensional ℝ F'] (B : E →L[ℝ] F →L[ℝ] G)
    (R : E' →L[ℝ] E) (S : F' →L[ℝ] F) :
    (B.bilinearComp R S).bilinearHilbertSchmidtNorm ≤
      B.bilinearHilbertSchmidtNorm * ‖R‖ * ‖S‖ := by
  have heq : B.bilinearComp R S = ((B.comp R).flip.comp S).flip := by ext; rfl
  rw [heq, bilinearHilbertSchmidtNorm_flip]
  calc
    ((B.comp R).flip.comp S).bilinearHilbertSchmidtNorm ≤
        (B.comp R).flip.bilinearHilbertSchmidtNorm * ‖S‖ :=
      bilinearHilbertSchmidtNorm_comp_le _ _
    _ = (B.comp R).bilinearHilbertSchmidtNorm * ‖S‖ := by
      rw [bilinearHilbertSchmidtNorm_flip]
    _ ≤ (B.bilinearHilbertSchmidtNorm * ‖R‖) * ‖S‖ :=
      mul_le_mul_of_nonneg_right (bilinearHilbertSchmidtNorm_comp_le _ _) (norm_nonneg _)

/-- A type (1,2) tensor has one output and two input operator-norm factors. -/
theorem bilinearHilbertSchmidtNorm_transport_le
    {E' F' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    [FiniteDimensional ℝ F'] (L : G →L[ℝ] H) (B : E →L[ℝ] F →L[ℝ] G)
    (R : E' →L[ℝ] E) (S : F' →L[ℝ] F) :
    ((compL ℝ F' G H L).comp (B.bilinearComp R S)).bilinearHilbertSchmidtNorm ≤
      (‖L‖ * ‖R‖ * ‖S‖) * B.bilinearHilbertSchmidtNorm := by
  calc
    _ ≤ ‖L‖ * (B.bilinearComp R S).bilinearHilbertSchmidtNorm :=
      bilinearHilbertSchmidtNorm_postcomp_le _ _
    _ ≤ ‖L‖ * (B.bilinearHilbertSchmidtNorm * ‖R‖ * ‖S‖) :=
      mul_le_mul_of_nonneg_left (bilinearHilbertSchmidtNorm_bilinearComp_le _ _ _)
        (norm_nonneg _)
    _ = _ := by ring

end ContinuousLinearMap

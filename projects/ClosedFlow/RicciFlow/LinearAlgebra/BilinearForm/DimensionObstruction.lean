/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-! # A dimension obstruction for pairing matrices near the identity -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace LinearMap.BilinForm

/-- More vectors than the ambient dimension cannot have a pairing matrix
whose total entrywise absolute error from the identity is less than one.
The bilinear form need not be positive or symmetric. No norm, nonzero
dimension or coordinate system is required on the ambient vector space. -/
theorem one_le_sum_abs_apply_sub_identity_of_finrank_lt
    {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℝ V) (v : ι → V)
    (hdim : Module.finrank ℝ V < Fintype.card ι) :
    1 ≤ ∑ i, ∑ j, |B (v i) (v j) - (if i = j then 1 else 0)| := by
  classical
  let L : EuclideanSpace ℝ ι →ₗ[ℝ] V :=
    { toFun := fun c => ∑ i, c i • v i
      map_add' := by
        intro c d
        change (∑ i, (c i + d i) • v i) = (∑ i, c i • v i) + ∑ i, d i • v i
        simp only [add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r c
        change (∑ i, (r * c i) • v i) = r • ∑ i, c i • v i
        simp only [mul_smul, Finset.smul_sum] }
  have hker : LinearMap.ker L ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa only [finrank_euclideanSpace] using hdim)
  obtain ⟨w, hw, hwn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let c : EuclideanSpace ℝ ι := ‖w‖⁻¹ • w
  have hcn : ‖c‖ = 1 := norm_smul_inv_norm hwn
  have hLc : L c = 0 := by
    change L (‖w‖⁻¹ • w) = 0
    rw [map_smul, LinearMap.mem_ker.mp hw, smul_zero]
  have hcb (i : ι) : |c i| ≤ 1 := by
    simpa only [Real.norm_eq_abs, hcn] using PiLp.norm_apply_le c i
  have hcsq : (∑ i, (c i) ^ 2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hcn, one_pow]
  have hgram : (∑ i, ∑ j, c i * c j * B (v i) (v j)) = 0 := by
    have he : B (L c) (L c) = ∑ i, ∑ j, c i * c j * B (v i) (v j) := by
      change B (∑ i, c i • v i) (∑ j, c j • v j) = _
      rw [B.map_sum₂]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [smul_left, smul_right]
      ring
    rw [hLc, zero_left] at he
    exact he.symm
  have hdiag : (∑ i, ∑ j, c i * c j * (if i = j then (1 : ℝ) else 0)) =
      ∑ i, (c i) ^ 2 := by simp [pow_two]
  have he : (∑ i, ∑ j, c i * c j *
      (B (v i) (v j) - (if i = j then 1 else 0))) = -1 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hgram, hdiag, hcsq]
    norm_num
  calc
    1 = |∑ i, ∑ j, c i * c j *
        (B (v i) (v j) - (if i = j then 1 else 0))| := by rw [he]; norm_num
    _ ≤ ∑ i, |∑ j, c i * c j *
        (B (v i) (v j) - (if i = j then 1 else 0))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |c i * c j *
        (B (v i) (v j) - (if i = j then 1 else 0))| :=
      Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have hc : |c i * c j| ≤ 1 := by
        simpa only [abs_mul, one_mul] using
          mul_le_mul (hcb i) (hcb j) (abs_nonneg _) zero_le_one
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (abs_nonneg _)

end LinearMap.BilinForm

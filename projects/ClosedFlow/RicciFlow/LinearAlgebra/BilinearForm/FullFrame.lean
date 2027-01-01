/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.BilinearForm.DimensionObstruction

/-! # Full-frame control from a small total Gram error

The finite-dimensional good-set step in Bamler III after
`eq_int_chi_X_small`. The form may be nonsymmetric: both Gram indices
and the final pairing orientation are retained explicitly.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace LinearMap.BilinForm

/-- A full family with total absolute Gram error at most one half controls
the quadratic value of every vector, without a positivity or symmetry premise. -/
theorem apply_self_le_two_mul_sum_sq_of_gram_error_le_half
    {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℝ V) (v : ι → V)
    (hdim : Fintype.card ι = Module.finrank ℝ V)
    (hgram : (∑ i, ∑ j, |B (v i) (v j) - (if i = j then 1 else 0)|) ≤ (1 / 2 : ℝ))
    (w : V) :
    B w w ≤ 2 * ∑ i, (B w (v i)) ^ 2 := by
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
  have hcoercive (c : EuclideanSpace ℝ ι) : (∑ i, (c i) ^ 2) ≤ 2 * B (L c) (L c) := by
    let S := ∑ i, (c i) ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hci (i : ι) : (c i) ^ 2 ≤ S :=
      Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i)
    have hcij (i j : ι) : |c i * c j| ≤ S := by
      rw [abs_mul]
      nlinarith only [sq_nonneg (|c i| - |c j|), sq_abs (c i), sq_abs (c j), hci i, hci j]
    have hexpand : B (L c) (L c) = ∑ i, ∑ j, c i * c j * B (v i) (v j) := by
      change B (∑ i, c i • v i) (∑ j, c j • v j) = _
      rw [B.map_sum₂]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [smul_left, smul_right]
      ring
    have hdiag : (∑ i, ∑ j, c i * c j * (if i = j then (1 : ℝ) else 0)) = S := by
      simp [S, pow_two]
    have herror : |B (L c) (L c) - S| ≤ S / 2 := by
      calc
        _ = |∑ i, ∑ j, c i * c j *
            (B (v i) (v j) - (if i = j then 1 else 0))| := by
          simp only [mul_sub, Finset.sum_sub_distrib]
          rw [← hexpand, hdiag]
        _ ≤ ∑ i, |∑ j, c i * c j *
            (B (v i) (v j) - (if i = j then 1 else 0))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, ∑ j, |c i * c j *
            (B (v i) (v j) - (if i = j then 1 else 0))| :=
          Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i, ∑ j, S * |B (v i) (v j) - (if i = j then 1 else 0)| := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hcij i j) (abs_nonneg _)
        _ = S * ∑ i, ∑ j, |B (v i) (v j) - (if i = j then 1 else 0)| := by
          simp only [Finset.mul_sum]
        _ ≤ S / 2 := by
          simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hgram hS
    have hh := (abs_le.mp herror).1
    change S ≤ 2 * B (L c) (L c)
    linarith only [hh]
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    have hh := hcoercive c
    rw [hc, zero_left, mul_zero] at hh
    ext i
    have hi : (c i) ^ 2 ≤ 0 :=
      (Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i)).trans hh
    exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simpa only [finrank_euclideanSpace] using hdim)).mp hinj
  obtain ⟨c, rfl⟩ := hsurj w
  have hsum : B (L c) (L c) = ∑ i, c i * B (L c) (v i) := by
    change B (L c) (∑ i, c i • v i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [smul_right]
  have hQ : 0 ≤ ∑ i, (B (L c) (v i)) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hB : 0 ≤ B (L c) (L c) := by
    have hh := hcoercive c
    have hS : 0 ≤ ∑ i, (c i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    linarith only [hh, hS]
  by_cases hz : B (L c) (L c) = 0
  · rw [hz]
    exact mul_nonneg (by norm_num) hQ
  · have hpos : 0 < B (L c) (L c) := lt_of_le_of_ne hB (Ne.symm hz)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => c i) (fun i => B (L c) (v i))
    rw [← hsum] at hcs
    apply (mul_le_mul_iff_right₀ hpos).mp
    calc
      B (L c) (L c) * B (L c) (L c) = B (L c) (L c) ^ 2 := by ring
      _ ≤ (∑ i, (c i) ^ 2) * ∑ i, (B (L c) (v i)) ^ 2 := hcs
      _ ≤ (2 * B (L c) (L c)) * ∑ i, (B (L c) (v i)) ^ 2 :=
        mul_le_mul_of_nonneg_right (hcoercive c) hQ
      _ = B (L c) (L c) * (2 * ∑ i, (B (L c) (v i)) ^ 2) := by ring

end LinearMap.BilinForm

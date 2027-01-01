/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Matrix.PosDef
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscWeight

/-! # Real determinant cost of the inverse trace -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

open Matrix

/-- The exponent is the number of remaining real eigenvalues.
The estimate also holds for a singular positive semidefinite form. -/
def nativeDiscSpectrumContract : Prop :=
  ∀ {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ), B.PosSemidef →
    ∀ c : Fin m → ℝ, B.det * (c ⬝ᵥ c) ≤ B.trace ^ (m - 1) * (c ⬝ᵥ B *ᵥ c)

private theorem except_one {m : ℕ} (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) (j : Fin m) :
    ∏ i, a i ≤ (∑ i, a i) ^ (m - 1) * a j := by
  have h : ∏ i ∈ Finset.univ.erase j, a i ≤
      ∏ _i ∈ Finset.univ.erase j, ∑ i, a i :=
    Finset.prod_le_prod₀ (fun i _ => ha i)
      (fun i _ => Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ i))
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_fin] at h
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  exact mul_le_mul_of_nonneg_right h (ha j)

private theorem positive_difference {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (h : B.PosSemidef) :
    (B.trace ^ (m - 1) • B - B.det • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef := by
  let a := h.isHermitian.eigenvalues
  let t := B.trace ^ (m - 1)
  have hd : B.det = ∏ i, a i := h.isHermitian.det_eq_prod_eigenvalues
  have ht : B.trace = ∑ i, a i := h.isHermitian.trace_eq_sum_eigenvalues
  have hp : (diagonal (t • a - B.det • (1 : Fin m → ℝ))).PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    change 0 ≤ B.trace ^ (m - 1) * a i - B.det * 1
    rw [ht, hd, mul_one]
    exact sub_nonneg.mpr (except_one a h.eigenvalues_nonneg i)
  let U := h.isHermitian.eigenvectorUnitary
  let C := Unitary.conjStarAlgAut ℝ _ U
  have hc : (C (diagonal (t • a - B.det • (1 : Fin m → ℝ)))).PosSemidef :=
    hp.mul_mul_conjTranspose_same (U : Matrix (Fin m) (Fin m) ℝ)
  have he : C (diagonal a) = B := h.isHermitian.spectral_theorem.symm
  have hs : diagonal (t • a - B.det • (1 : Fin m → ℝ)) =
      diagonal (t • a) - diagonal (B.det • (1 : Fin m → ℝ)) :=
    (diagonal_sub _ _).symm
  rw [hs, diagonal_smul, diagonal_smul, diagonal_one', map_sub, map_smul,
    map_smul, map_one, he] at hc
  exact hc

/-- Bound the determinant by one eigenvalue times the remaining
trace powers. Conjugate the resulting diagonal order back. -/
theorem native_disc_spectrum : nativeDiscSpectrumContract := by
  intro m B h c
  have hc := (positive_difference B h).dotProduct_mulVec_nonneg c
  rw [star_trivial, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, sub_nonneg] at hc
  exact hc

end DifferentialGeometry.PDE.RicciFlow
end

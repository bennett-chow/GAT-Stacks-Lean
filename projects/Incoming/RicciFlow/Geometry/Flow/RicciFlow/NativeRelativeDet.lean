/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Matrix.Order
import RicciFlow.Geometry.Flow.RicciFlow.NativeFormLineBound

/-! # Upper order from the relative determinant -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Matrix

/-- All relative eigenvalues are at least one. Each one is
therefore at most the product. -/
def nativeRelativeDetContract : Prop :=
  ∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℝ), B.PosDef →
    (A - B).PosSemidef → ((A.det / B.det) • B - A).PosSemidef

open FCapacityCanonicalApproximation

private theorem excess_det {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ}
    (hs : S.PosSemidef) :
    ((1 + S).det • (1 : Matrix (Fin m) (Fin m) ℝ) - (1 + S)).PosSemidef := by
  obtain ⟨U, -, hu, he⟩ := real_spectral hs.1
  let d := fun i => 1 + hs.1.eigenvalues i
  have hd : ∀ i, 1 ≤ d i := fun i => le_add_of_nonneg_right (hs.eigenvalues_nonneg i)
  have h : 1 + S = U * diagonal d * star U := by
    have hh : diagonal d = 1 + diagonal hs.1.eigenvalues := by
      rw [← diagonal_one, diagonal_add]
    rw [hh, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hu, ← he]
  have hp : ((diagonal d).det • (1 : Matrix (Fin m) (Fin m) ℝ) -
      diagonal d).PosSemidef := by
    rw [det_diagonal, ← diagonal_one, ← diagonal_smul, diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    have hb := Finset.prod_mono_set_of_one_le₀ hd (Finset.subset_univ {i})
    simpa [Pi.le_def, sub_nonneg] using hb
  rw [h, det_conj_of_unitary hu]
  have hq := hp.mul_mul_conjTranspose_same U
  rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, ← star_eq_conjTranspose, hu] at hq

/-- Reduce the reference to the identity and transfer the
semidefinite order back by the inverse congruence. -/
theorem native_relative_det : nativeRelativeDetContract := by
  intro m A B hb hd
  obtain ⟨P, hpp, hp, he⟩ := real_posDef_reduce hb
  have hi := (Matrix.isUnit_iff_isUnit_det P).mpr hp
  have h := excess_det (hd.conjTranspose_mul_mul_same P)
  have hs : 1 + Pᴴ * (A - B) * P = Pᴴ * A * P := by
    rw [Matrix.mul_sub, Matrix.sub_mul, he]
    abel
  rw [hs, real_reduce_det hpp A] at h
  apply (Matrix.IsUnit.posSemidef_star_left_conjugate_iff hi).mp
  rw [star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, he]
  exact h

end DifferentialGeometry.PDE.RicciFlow
end

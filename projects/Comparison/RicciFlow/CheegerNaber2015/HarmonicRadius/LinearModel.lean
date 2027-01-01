/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Ellipticity
import RicciFlow.CheegerNaber2015.Splitting.Euclidean
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Flat linear models for the entrywise harmonic-chart test

The map stretches the all-ones direction by a and fixes its orthogonal
complement. Its pullback Gram matrix has identical entry errors
(a²−1)/n and least squared stretch a² for 0 < a ≤ 1.
-/

noncomputable section
open Set Manifold
open scoped Manifold ContDiff InnerProductSpace ENNReal
namespace DifferentialGeometry.HarmonicRadius
open Geometry.Operator Geometry.Connection
namespace LinearModel

def ones (n : ℕ) : Coordinates n := WithLp.toLp 2 fun _ => 1

private def sumCoordinates (n : ℕ) : Coordinates n →L[ℝ] ℝ :=
  ∑ i : Fin n, EuclideanSpace.proj i

private theorem sumCoordinates_apply {n : ℕ} (z : Coordinates n) :
    sumCoordinates n z = ∑ i, z i := by simp [sumCoordinates, sum_apply]

/-- Stretch by a along the line of all-ones vectors. -/
def stretch (n : ℕ) (a : ℝ) : Coordinates n →L[ℝ] Coordinates n :=
  ContinuousLinearMap.id ℝ _ + ((a - 1) / n) • (sumCoordinates n).smulRight (ones n)

theorem stretch_apply {n : ℕ} (a : ℝ) (z : Coordinates n) :
    stretch n a z = z + (((a - 1) / n) * ∑ i, z i) • ones n := by
  simp [stretch, sumCoordinates_apply, smul_smul]

private theorem stretch_component {n : ℕ} (a : ℝ) (z : Coordinates n) (i : Fin n) :
    stretch n a z i = z i + (a - 1) / n * ∑ j, z j := by
  rw [stretch_apply]
  simp [ones]

private theorem sum_stretch {n : ℕ} (hn : 0 < n) (a : ℝ) (z : Coordinates n) :
    ∑ i, stretch n a z i = a * ∑ i, z i := by
  simp only [stretch_component, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
  ring

private theorem stretch_inverse {n : ℕ} (hn : 0 < n) (a : ℝ) (ha : a ≠ 0) (z : Coordinates n) :
    stretch n a⁻¹ (stretch n a z) = z := by
  ext i
  rw [stretch_component, stretch_component, sum_stretch hn]
  field_simp [ha, show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
  ring

def equiv (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 < a) :
    Coordinates n ≃L[ℝ] Coordinates n :=
  { stretch n a with
    invFun := stretch n a⁻¹
    left_inv := stretch_inverse hn a ha.ne'
    right_inv := fun z => by
      change stretch n a (stretch n a⁻¹ z) = z
      simpa only [inv_inv] using stretch_inverse hn a⁻¹ (inv_ne_zero ha.ne') z
    continuous_toFun := (stretch n a).continuous
    continuous_invFun := (stretch n a⁻¹).continuous }

theorem stretch_ones {n : ℕ} (hn : 0 < n) (a : ℝ) : stretch n a (ones n) = a • ones n := by
  ext i
  rw [stretch_component]
  simp [ones, hn.ne']

theorem norm_ones_pos {n : ℕ} (hn : 0 < n) : 0 < ‖ones n‖ := by
  apply norm_pos_iff.mpr
  intro he
  have := congrArg (fun v : Coordinates n => v ⟨0, hn⟩) he
  simp [ones] at this

private theorem stretch_single {n : ℕ} (a : ℝ) (i : Fin n) :
    stretch n a (EuclideanSpace.single i 1) =
      EuclideanSpace.single i 1 + ((a - 1) / n) • ones n := by
  rw [stretch_apply]
  simp

private theorem inner_ones (n : ℕ) : ⟪ones n, ones n⟫_ℝ = n := by
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
  simp [ones]

theorem inner_stretch_single {n : ℕ} (hn : 0 < n) (a : ℝ) (i j : Fin n) :
    ⟪stretch n a (EuclideanSpace.single i 1), stretch n a (EuclideanSpace.single j 1)⟫_ℝ =
      (if i = j then 1 else 0) + (a ^ 2 - 1) / n := by
  rw [stretch_single, stretch_single, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    inner_ones]
  have hii := orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℝ)) i j
  rw [hii, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  simp only [ones, PiLp.toLp_apply, map_one, mul_one]
  field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
  ring

end LinearModel
end DifferentialGeometry.HarmonicRadius

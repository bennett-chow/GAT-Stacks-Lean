/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.HorizontalModes
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricShift

/-! # Bounds on the stationary components at the reference time

At time one half the horizontal metric is twice the unit round metric. The
exact product norm and the orthogonal trace decomposition give pointwise bounds
for each of the four evolution modes from the single cylindrical norm bound.
-/

noncomputable section
open Set Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness
namespace BryantLaw
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp [LinkAmbient]⟩
local notation "I₃" => 𝓡 3
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "g₃" => roundLinkMetric
local notation "LField" => Tensor0SField (I := I₃) (M := RoundLink) (n := ∞)
local notation "PField" => Tensor0SField (I := P) (M := RoundLink × ℝ) (n := ∞)

/-- The norm of a covariant zero-tensor is the absolute value of its unique
scalar evaluation. -/
theorem round_rank_zero_norm (x : RoundLink) (χ : Tensor0SSpace 0 I₃ x) :
    Real.sqrt (normSq0S g₃ x 0 χ) = |χ Fin.elim0| := by
  classical
  obtain ⟨b, hb⟩ := Tensor0SBundle.exists_orthonormal_basis g₃ x
  rw [normSq0S_identity_eq_sum_sq g₃ x 0 b (metricInverseInBasis_of_orthonormal g₃ b hb),
    Fintype.sum_unique, Real.sqrt_sq_eq_abs]
  apply congrArg abs
  apply congrArg χ
  exact Subsingleton.elim _ _

/-- Orthogonality of the trace-free part to the round link metric. -/
theorem round_horizontal_norm_decomposition (H : LField 2) (x : RoundLink) :
    normSq0S g₃ x 2 (H x) = normSq0S g₃ x 2 (horizontalTF H x) +
      3 * (horizontalTrace H x) ^ 2 := by
  rw [horizontalTF_apply, normSq0S_sub_smul_metricTensor0S, finrank_euclideanSpace_fin]
  change _ = _ - 2 * (1 / 3 * metricTracePair0SAt g₃ (H x)) * metricTracePair0SAt g₃ (H x) +
    (1 / 3 * metricTracePair0SAt g₃ (H x)) ^ 2 * (3 : ℕ) +
    3 * (1 / 3 * metricTracePair0SAt g₃ (H x)) ^ 2
  push_cast
  ring

/-- The time-one-half cylinder norm controls every initial mode in the unit
link metric. The horizontal constants include the metric scale two. -/
theorem cylinder_initial_block_bounds {A : PField 2} {H : LField 2} {σ : LField 1} {χ : LField 0}
    (hor : IsCylinderComponent A H horizontalSlots)
    (mix : IsCylinderComponent A σ mixedSlots) (ax : IsCylinderComponent A χ axialSlots)
    (x : RoundLink) (z : ℝ) (sym : ∀ v w, A (x, z) (vec2 (I := P) v w) = A (x, z) (vec2 w v))
    {B : ℝ} (h : Real.sqrt (normSq0S (cylinderMetric (scaleMetric 2 (by norm_num) g₃))
      (x, z) 2 (A (x, z))) ≤ B) :
    |horizontalTrace H x| ≤ 2 * B ∧
      Real.sqrt (normSq0S g₃ x 2 (horizontalTF H x)) ≤ 2 * B ∧
      Real.sqrt (normSq0S g₃ x 1 (σ x)) ≤ B ∧ Real.sqrt (normSq0S g₃ x 0 (χ x)) ≤ B := by
  have hB := (Real.sqrt_nonneg _).trans h
  have hn := normSq_cylinder_blocks g₃ (by norm_num : (0 : ℝ) < 2) x z (A (x, z)) (H x)
    (σ x) (χ x Fin.elim0) (hor.horizontal_eval x z)
    (fun v => ⟨mix.mixed_eval x z v, (sym _ _).trans (mix.mixed_eval x z v)⟩) (ax.axial_eval x z)
  have hsq := (Real.sqrt_le_left hB).mp h
  rw [hn, round_horizontal_norm_decomposition] at hsq
  have hσ := normSq0S_nonneg g₃ x 1 (σ x)
  have hk := normSq0S_nonneg g₃ x 2 (horizontalTF H x)
  have hφ := sq_nonneg (horizontalTrace H x)
  have hχ := sq_nonneg (χ x Fin.elim0)
  have h2 : 0 ≤ 2 * B := by positivity
  refine ⟨?_, (Real.sqrt_le_left h2).mpr ?_, (Real.sqrt_le_left hB).mpr ?_, ?_⟩
  · rw [← Real.sqrt_sq_eq_abs, Real.sqrt_le_left h2]
    nlinarith only [hsq, hσ, hk, hχ, hφ]
  · nlinarith only [hsq, hσ, hχ, hφ]
  · nlinarith only [hsq, hk, hχ, hφ]
  · rw [round_rank_zero_norm, ← Real.sqrt_sq_eq_abs, Real.sqrt_le_left hB]
    nlinarith only [hsq, hk, hσ, hφ]

end BryantLaw

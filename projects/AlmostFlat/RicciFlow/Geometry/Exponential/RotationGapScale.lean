/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.Orthogonal.PowerGap

/-! # A dimension-uniform scale for the short-loop rotation gap

The small parameter is selected before the model inner-product space and
orthogonal operator. Its estimate matches the actual affine commutator error;
no geometric chart or metric enters its choice.
-/

noncomputable section
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
universe u

/-- Choose a positive near-translation scale before all geometric inputs.
Any orthogonal defect power with the actual commutator-error bound forces the
rotation to lie within theta of the identity, uniformly for depths at most D. -/
theorem exists_shortLoop_rotation_gap_scale (n D : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 1000 ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E],
        (E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) → ∀ U : E ≃ₗᵢ[ℝ] E,
          ∀ d : ℕ, 1 ≤ d → d ≤ D →
          ‖(ContinuousLinearMap.id ℝ E - U.toContinuousLinearEquiv.toContinuousLinearMap) ^ d‖ ≤
            4 * ((2 : ℝ) ^ d - 1) * (5 * η + 10800 * η ^ 2) →
          ‖U.toContinuousLinearEquiv.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ < θ := by
  obtain ⟨c, hc, hgap⟩ :=
    LinearIsometryEquiv.exists_uniform_one_sub_pow_opNorm_lower_bound.{u} n D hθ
  let η := min (1 / 1000 : ℝ) (c / (86440 * (2 : ℝ) ^ D))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hc (by positivity))
  have hηsmall : η ≤ 1 / 1000 := min_le_left _ _
  have hηc : η * (86440 * (2 : ℝ) ^ D) ≤ c :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨η, hη, hηsmall, ?_⟩
  intro E _ _ e U d hd hdD hbound
  by_contra hnot
  have hlower := hgap E e U (le_of_not_gt hnot) d hd hdD
  have hpow : (2 : ℝ) ^ d ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) hdD
  have hηsq : η ^ 2 ≤ η := by nlinarith
  have herror : 4 * ((2 : ℝ) ^ d - 1) * (5 * η + 10800 * η ^ 2) ≤ c / 2 := by
    calc
      _ ≤ 4 * (2 : ℝ) ^ D * (10805 * η) := by
        gcongr
        · linarith
        · nlinarith
      _ ≤ c / 2 := by nlinarith [hηc]
  linarith

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

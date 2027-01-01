/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lorentz boosts

The explicit boost with parameter `c` preserves the indefinite bilinear form
`t * s - ⟪x, y⟫`. The construction uses the ordinary product as a topological
vector space; it does not assert preservation of its positive definite norm.
-/

open scoped InnerProductSpace

namespace LorentzBoost

variable {V : Type*} [NormedAddCommGroup V]

/-- The positive time coefficient of a boost. -/
noncomputable def radius (c : V) : ℝ := Real.sqrt (1 + ‖c‖ ^ 2)

/-- The defining identity for the time coefficient. -/
theorem radius_sq (c : V) : radius c ^ 2 = 1 + ‖c‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The time coefficient is strictly greater than the spatial norm. -/
theorem norm_lt_radius (c : V) : ‖c‖ < radius c := by
  have hs := radius_sq c
  have hp : 0 ≤ radius c := Real.sqrt_nonneg _
  nlinarith [norm_nonneg c]

@[simp]
theorem radius_neg (c : V) : radius (-c) = radius c := by simp [radius]

@[simp]
theorem radius_zero : radius (0 : V) = 1 := by simp [radius]

variable [InnerProductSpace ℝ V]

/-- The Lorentz bilinear form, with one positive time direction. -/
def bilinear (p q : ℝ × V) : ℝ := p.1 * q.1 - ⟪p.2, q.2⟫_ℝ

/-- The explicit boost, bundled as a continuous linear map. -/
noncomputable def boostCLM (c : V) : (ℝ × V) →L[ℝ] (ℝ × V) :=
  ((radius c • ContinuousLinearMap.fst ℝ ℝ V) -
    (innerSL ℝ c).comp (ContinuousLinearMap.snd ℝ ℝ V)).prod
      (ContinuousLinearMap.snd ℝ ℝ V +
        (((radius c + 1)⁻¹ • (innerSL ℝ c).comp
          (ContinuousLinearMap.snd ℝ ℝ V)) -
            ContinuousLinearMap.fst ℝ ℝ V).smulRight c)

/-- Both components of the actual boost. -/
theorem boostCLM_apply (c : V) (p : ℝ × V) :
    boostCLM c p = (radius c * p.1 - ⟪c, p.2⟫_ℝ,
      p.2 + (⟪c, p.2⟫_ℝ / (radius c + 1) - p.1) • c) := by
  simp [boostCLM, div_eq_mul_inv, mul_comm]

omit [InnerProductSpace ℝ V] in
private theorem scalar_identity (c : V) (t s a b : ℝ) :
    (radius c * t - a) * (radius c * s - b) -
      (t * s + (a / (radius c + 1) - t) * b +
        (b / (radius c + 1) - s) * a +
        ((a / (radius c + 1) - t) * (b / (radius c + 1) - s)) * ‖c‖ ^ 2) =
      0 := by
  have hr : radius c + 1 ≠ 0 := by
    have := norm_lt_radius c
    linarith [norm_nonneg c]
  have hs : ‖c‖ ^ 2 = radius c ^ 2 - 1 := by linarith [radius_sq c]
  rw [hs]
  field_simp
  ring

/-- A boost preserves the full indefinite bilinear form. -/
theorem bilinear_boost (c : V) (p q : ℝ × V) :
    bilinear (boostCLM c p) (boostCLM c q) = bilinear p q := by
  rw [boostCLM_apply, boostCLM_apply]
  simp only [bilinear, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hcomm : ⟪p.2, c⟫_ℝ = ⟪c, p.2⟫_ℝ := real_inner_comm _ _
  rw [hcomm]
  have h := scalar_identity c p.1 q.1 ⟪c, p.2⟫_ℝ ⟪c, q.2⟫_ℝ
  nlinarith only [h]

omit [InnerProductSpace ℝ V] in
private theorem inverse_scalars (c : V) (t a : ℝ) :
    radius c * (radius c * t - a) +
        (a + (a / (radius c + 1) - t) * ‖c‖ ^ 2) = t ∧
      (a / (radius c + 1) - t) +
        (a + (a / (radius c + 1) - t) * ‖c‖ ^ 2) / (radius c + 1) +
          (radius c * t - a) = 0 := by
  have hr : radius c + 1 ≠ 0 := by
    have := norm_lt_radius c
    linarith [norm_nonneg c]
  have hs : ‖c‖ ^ 2 = radius c ^ 2 - 1 := by linarith [radius_sq c]
  rw [hs]
  constructor <;> field_simp <;> ring

/-- Negating the parameter gives a left inverse. -/
@[simp]
theorem boostCLM_neg_apply (c : V) (p : ℝ × V) :
    boostCLM (-c) (boostCLM c p) = p := by
  rw [boostCLM_apply, boostCLM_apply]
  simp only [radius_neg, inner_neg_left, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, ← neg_add]
  apply Prod.ext
  · simpa only [sub_neg_eq_add] using (inverse_scalars c p.1 ⟪c, p.2⟫_ℝ).1
  · change p.2 + (⟪c, p.2⟫_ℝ / (radius c + 1) - p.1) • c +
        (-(⟪c, p.2⟫_ℝ + (⟪c, p.2⟫_ℝ / (radius c + 1) - p.1) * ‖c‖ ^ 2) /
          (radius c + 1) - (radius c * p.1 - ⟪c, p.2⟫_ℝ)) • (-c) = p.2
    rw [smul_neg, ← neg_smul, add_assoc, ← add_smul]
    have hs := (inverse_scalars c p.1 ⟪c, p.2⟫_ℝ).2
    convert add_zero p.2 using 1
    congr 1
    convert zero_smul ℝ c using 1
    congr 1
    simp only [neg_div]
    linarith only [hs]

/-- Negating the parameter also gives a right inverse. -/
@[simp]
theorem boostCLM_apply_neg (c : V) (p : ℝ × V) :
    boostCLM c (boostCLM (-c) p) = p := by
  simpa using boostCLM_neg_apply (-c) p

/-- The boost as a continuous linear equivalence. -/
noncomputable def boost (c : V) : (ℝ × V) ≃L[ℝ] (ℝ × V) :=
  ContinuousLinearEquiv.equivOfInverse (boostCLM c) (boostCLM (-c))
    (boostCLM_neg_apply c) (boostCLM_apply_neg c)

@[simp]
theorem boost_apply (c : V) (p : ℝ × V) : boost c p = boostCLM c p := rfl

@[simp]
theorem boost_symm_apply (c : V) (p : ℝ × V) :
    (boost c).symm p = boostCLM (-c) p := rfl

/-- At the zero parameter the boost is the identity. -/
@[simp]
theorem boostCLM_zero (p : ℝ × V) : boostCLM 0 p = p := by
  simp [boostCLM_apply]

end LorentzBoost

/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The fixed normal bundle for a moving immersion

The linear algebra is in the splitting at the initial immersion. The
tangent vectors of the new immersion have the form (A v, B v). Solving
for a representative in the old normal fiber makes the principal part
of the system transparent. No existence of geometric flows is assumed
or proved here.
-/

open scoped InnerProductSpace

namespace RicciFlow.MeanCurvature

/-- A small perturbation of the identity has an explicit lower bound. -/
-- BEGIN READER graph_lower
theorem graph_lower {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V →ₗ[ℝ] V) (c : ℝ) (small : ∀ v, ‖v - A v‖ ≤ c * ‖v‖) (v : V) :
    (1 - c) * ‖v‖ ≤ ‖A v‖ := by
  have h := norm_add_le (v - A v) (A v)
  rw [sub_add_cancel] at h
  linarith [small v]
-- END READER graph_lower

/-- In finite dimension the lower bound gives both injectivity and surjectivity. -/
-- BEGIN READER graph_invertible
theorem graph_invertible {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] V) (c : ℝ) (hc : c < 1)
    (small : ∀ v, ‖v - A v‖ ≤ c * ‖v‖) : Function.Bijective A := by
  have hi : Function.Injective A := by
    intro x y hxy
    by_contra bad
    have h := graph_lower A c small (x - y)
    rw [map_sub, hxy, sub_self, norm_zero] at h
    exact (mul_pos (sub_pos.mpr hc) (norm_pos_iff.mpr (sub_ne_zero.mpr bad))).not_ge h
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
-- END READER graph_invertible

/-- The normal representative is uniquely specified by the tangent error. -/
-- BEGIN READER graph_representative
theorem graph_representative {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E] (A : V ≃ₗ[ℝ] V) (B : V →ₗ[ℝ] E) (x : V) (y w : E) :
    (∃ v, x = A v ∧ y = B v + w) ↔ y - B (A.symm x) = w := by
  constructor
  · rintro ⟨v, rfl, rfl⟩
    rw [A.symm_apply_apply, add_sub_cancel_left]
  · intro h
    exact ⟨A.symm x, (A.apply_symm_apply x).symm, by rw [← h, add_comm, sub_add_cancel]⟩
-- END READER graph_representative

/-- The operator on the ambient splitting is linear and kills moving tangents. -/
-- BEGIN READER graph_quotient
theorem graph_quotient {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup E]
    [Module ℝ E] (A : V ≃ₗ[ℝ] V) (B : V →ₗ[ℝ] E) :
    ∃ Q : V × E →ₗ[ℝ] E, (∀ x y, Q (x, y) = y - B (A.symm x)) ∧
      (∀ v, Q (A v, B v) = 0) ∧ ∀ w, Q (0, w) = w := by
  let Q : V × E →ₗ[ℝ] E := LinearMap.snd ℝ V E -
    B.comp (A.symm.toLinearMap.comp (LinearMap.fst ℝ V E))
  have h : ∀ x y, Q (x, y) = y - B (A.symm x) := fun _ _ ↦ rfl
  refine ⟨Q, h, fun v ↦ ?_, fun w ↦ ?_⟩
  · rw [h, A.symm_apply_apply, sub_self]
  · rw [h, map_zero, map_zero, sub_zero]
-- END READER graph_quotient

/-- Keeping the old normal component alone misses a correction term. -/
-- BEGIN READER graph_drift
theorem graph_drift {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup E]
    [Module ℝ E] (A : V ≃ₗ[ℝ] V) (B : V →ₗ[ℝ] E) (x v : V) (y : E) :
    (y + B v) - B (A.symm (x + A v)) = y - B (A.symm x) := by
  rw [map_add, A.symm_apply_apply, map_add, add_sub_add_right_eq_sub]
-- END READER graph_drift

/-- If the chosen velocity has the same class as H, the needed change
of labels is the unique solution of the tangential equation. -/
-- BEGIN READER graph_relabel
theorem graph_relabel {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup E]
    [Module ℝ E] (A : V ≃ₗ[ℝ] V) (B : V →ₗ[ℝ] E) (x : V) (y w : E)
    (velocity : w = y - B (A.symm x)) :
    ∃! v, (0, w) + (A v, B v) = (x, y) := by
  refine ⟨A.symm x, ?_, ?_⟩
  · ext
    · simp
    · simp [velocity]
  · intro v hv
    have hx : A v = x := by simpa using congrArg Prod.fst hv
    rw [← hx, A.symm_apply_apply]
-- END READER graph_relabel


/-- Trace with a fixed linear map. Every second derivative in the old
normal space survives unchanged. -/
-- BEGIN READER graph_trace
theorem graph_trace {V E ι : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup E]
    [Module ℝ E] (Q : V × E →ₗ[ℝ] E) (fix : ∀ w, Q (0, w) = w)
    (I : Finset ι) (g : ι → ℝ) (h : ι → E) (rest : ι → V × E) :
    Q (∑ i ∈ I, g i • ((0, h i) + rest i)) =
      ∑ i ∈ I, g i • (h i + Q (rest i)) := by
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ by rw [map_smul, map_add, fix])
-- END READER graph_trace

/-- The metric is the sum of the two squared lengths in the old splitting. -/
-- BEGIN READER graph_metric
theorem graph_metric {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (a b : W) (orth : ⟪a, b⟫_ℝ = 0) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [norm_add_sq_real, orth]
  ring
-- END READER graph_metric

/-- An upper bound for a positive definite metric gives a lower bound
for its inverse, evaluated on a covector. -/
-- BEGIN READER graph_inverse
theorem graph_inverse {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (g : W → W → ℝ) (ξ v : W) (C : ℝ) (hc : 0 < C)
    (rep : ∀ w, g v w = ⟪ξ, w⟫_ℝ)
    (upper : g ξ ξ ≤ C * ‖ξ‖ ^ 2)
    (cs : g v ξ ^ 2 ≤ g v v * g ξ ξ) (pos : 0 ≤ g v v) :
    ‖ξ‖ ^ 2 / C ≤ ⟪ξ, v⟫_ℝ := by
  rw [← rep v]
  by_cases h : ξ = 0
  · simpa [h] using pos
  have hp : 0 < ‖ξ‖ ^ 2 := pow_pos (norm_pos_iff.mpr h) _
  rw [rep ξ, real_inner_self_eq_norm_sq] at cs
  apply (div_le_iff₀ hc).mpr
  apply le_of_mul_le_mul_right _ hp
  linarith [mul_le_mul_of_nonneg_left upper pos]
-- END READER graph_inverse

/-- Strong ellipticity for a scalar symbol acting on a vector. -/
-- BEGIN READER graph_symbol
theorem graph_symbol {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (v : W) (q L : ℝ) (hq : L ≤ q) :
    L * ‖v‖ ^ 2 ≤ ⟪q • v, v⟫_ℝ := by
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right hq (sq_nonneg _)
-- END READER graph_symbol

/-- A point on the sphere of radius ρ about c lying on the ray in
direction u satisfies a quadratic equation in the ray parameter. -/
-- BEGIN READER graph_quadratic
theorem graph_quadratic {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (u c : W) (hu : ‖u‖ = 1) (r : ℝ) :
    ‖r • u - c‖ ^ 2 = r ^ 2 - 2 * r * ⟪u, c⟫_ℝ + ‖c‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, hu, mul_one, Real.norm_eq_abs,
    sq_abs]
  ring
-- END READER graph_quadratic

/-- Inside the sphere, a ray from the origin has exactly one positive root. -/
-- BEGIN READER graph_root
theorem graph_root (a D : ℝ) (inside : 0 < D) :
    ∃! r : ℝ, 0 < r ∧ r ^ 2 - 2 * a * r = D := by
  have h := Real.sq_sqrt (show 0 ≤ D + a ^ 2 by positivity)
  have hp := Real.sqrt_nonneg (D + a ^ 2)
  have low : 0 < a + Real.sqrt (D + a ^ 2) := by nlinarith
  have other : a - Real.sqrt (D + a ^ 2) < 0 := by nlinarith
  refine ⟨a + Real.sqrt (D + a ^ 2), ⟨low, by nlinarith⟩, ?_⟩
  rintro r ⟨hr, eq⟩
  have mul : (r - (a + Real.sqrt (D + a ^ 2))) *
      (r - (a - Real.sqrt (D + a ^ 2))) = 0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp mul).resolve_right (sub_pos.mpr (other.trans hr)).ne')
-- END READER graph_root

/-- Speed along the fixed ray. -/
-- BEGIN READER graph_ray
theorem graph_ray (a D m t : ℝ) (h : 0 < D - 2 * m * t + a ^ 2) :
    HasDerivAt (fun s ↦ a + Real.sqrt (D - 2 * m * s + a ^ 2))
      (-m / Real.sqrt (D - 2 * m * t + a ^ 2)) t := by
  have d : HasDerivAt (fun s ↦ D - 2 * m * s + a ^ 2) (-(2 * m * 1)) t :=
    (((hasDerivAt_id' t).const_mul (2 * m)).const_sub D).add_const (a ^ 2)
  convert (d.sqrt h.ne').const_add a using 1
  ring
-- END READER graph_ray

/-- The cosine between the ray and the sphere normal. -/
-- BEGIN READER graph_angle
theorem graph_angle {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (u c : W) (hu : ‖u‖ = 1) (r ρ : ℝ) :
    ⟪u, ρ⁻¹ • (r • u - c)⟫_ℝ = (r - ⟪u, c⟫_ℝ) / ρ := by
  rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hu, div_eq_mul_inv]
  ring
-- END READER graph_angle

/-- The normal component of the radial velocity is independent of the ray. -/
-- BEGIN READER graph_normal
theorem graph_normal (a b m ρ : ℝ) (hb : 0 < b) :
    -m / b * ((a + b - a) / ρ) = -m / ρ := by
  rw [add_sub_cancel_left, div_eq_mul_inv b ρ, ← mul_assoc, div_mul_cancel₀ _ hb.ne']
  ring
-- END READER graph_normal

/-- A radial graph can fail before the geometric extinction time. -/
-- BEGIN READER graph_lifetime
theorem graph_lifetime (R c m : ℝ) (hc : 0 < c) (hr : c < R) (hm : 0 < m) :
    0 < (R ^ 2 - c ^ 2) / (2 * m) ∧
      (R ^ 2 - c ^ 2) / (2 * m) < R ^ 2 / (2 * m) := by
  exact ⟨div_pos (by nlinarith) (by positivity),
    div_lt_div_of_pos_right (by nlinarith) (by positivity)⟩
-- END READER graph_lifetime

end RicciFlow.MeanCurvature

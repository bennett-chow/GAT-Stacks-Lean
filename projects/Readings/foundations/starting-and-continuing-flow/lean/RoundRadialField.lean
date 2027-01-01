/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Metric.Sphere.Round.GreatCircle

/-! # The radial test field on the unit sphere -/

noncomputable section

open Bundle Manifold Set Metric Module Real
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry.Geometry

namespace RicciFlow.Geometry.RoundRadialField

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The ray in the plane of the pole p and the initial tangent u. -/
def ray (p u : E) (s : ℝ) : E := cos s • p + sin s • u

/-- Rotate the radial part c of the vector, leaving its transverse part w fixed. -/
def alongRay (p u w : E) (c s : ℝ) : E :=
  (-c * sin s) • p + (c * cos s) • u + w

-- BEGIN READER initial_vector
theorem initial_vector (p u w : E) (c : ℝ) : alongRay p u w c 0 = c • u + w := by
  simp [alongRay]
-- END READER initial_vector

-- BEGIN READER ray_is_great_circle
theorem ray_is_great_circle (p : sphere (0 : E) 1) (u : E)
    (hu : ‖u‖ = 1) (hpu : ⟪(p : E), u⟫ = 0) (s : ℝ) :
    ray (p : E) u s = (greatCircle p u hu hpu s : E) := by
  rfl
-- END READER ray_is_great_circle

-- BEGIN READER along_ray_derivative
theorem along_ray_derivative (p u w : E) (c s : ℝ) :
    HasDerivAt (alongRay p u w c) ((-c) • ray p u s) s := by
  have h₁ := ((hasDerivAt_sin s).const_mul (-c)).smul_const p
  have h₂ := ((hasDerivAt_cos s).const_mul c).smul_const u
  unfold alongRay
  convert (h₁.add h₂).add_const w using 1
  simp [ray, smul_add, smul_smul]
-- END READER along_ray_derivative

-- BEGIN READER tangent_along_ray
theorem tangent_along_ray (p u w : E) (hp : ⟪p, p⟫ = 1) (hu : ⟪u, u⟫ = 1)
    (hpu : ⟪p, u⟫ = 0) (hpw : ⟪p, w⟫ = 0) (huw : ⟪u, w⟫ = 0) (c s : ℝ) :
    ⟪ray p u s, alongRay p u w c s⟫ = 0 := by
  have hup : ⟪u, p⟫ = 0 := (real_inner_comm p u).trans hpu
  simp only [ray, alongRay, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hpu, hup, hpw, huw, hp, hu]
  ring
-- END READER tangent_along_ray

-- BEGIN READER unchanged_length
theorem unchanged_length (p u w : E) (hp : ⟪p, p⟫ = 1) (hu : ⟪u, u⟫ = 1)
    (hpu : ⟪p, u⟫ = 0) (hpw : ⟪p, w⟫ = 0) (huw : ⟪u, w⟫ = 0) (c s : ℝ) :
    ‖alongRay p u w c s‖ ^ 2 = c ^ 2 + ‖w‖ ^ 2 := by
  have hup : ⟪u, p⟫ = 0 := (real_inner_comm p u).trans hpu
  have hwp : ⟪w, p⟫ = 0 := (real_inner_comm p w).trans hpw
  have hwu : ⟪w, u⟫ = 0 := (real_inner_comm u w).trans huw
  have hw : ⟪w, w⟫ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  rw [← real_inner_self_eq_norm_sq]
  simp only [alongRay, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hpu, hup, hpw, hwp, huw, hwu, hp, hu, hw, mul_zero, zero_add, add_zero, mul_one]
  nlinarith [congrArg (fun a : ℝ => c ^ 2 * a) (sin_sq_add_cos_sq s)]
-- END READER unchanged_length

-- BEGIN READER endpoint_expression
theorem endpoint_expression (p u w : E) (c s : ℝ) (h : 1 + cos s ≠ 0) :
    let q := ray p u s
    let v := c • u + w
    alongRay p u w c s = v - (c * sin s / (1 + cos s)) • (p + q) := by
  dsimp [alongRay, ray]
  have h₁ : c * sin s / (1 + cos s) * (1 + cos s) = c * sin s := by field_simp
  have h₂ : c * sin s / (1 + cos s) * sin s = c * (1 - cos s) := by
    field_simp
    nlinarith [congrArg (fun a : ℝ => c * a) (sin_sq_add_cos_sq s)]
  let k := c * sin s / (1 + cos s)
  change (-c * sin s) • p + (c * cos s) • u + w =
    c • u + w - k • (p + (cos s • p + sin s • u))
  have ec : k + k * cos s = c * sin s := by
    dsimp [k]
    linarith only [h₁]
  have es : k * sin s = c * (1 - cos s) := h₂
  simp only [smul_add, smul_smul]
  rw [neg_mul, es, ← ec]
  module
-- END READER endpoint_expression

-- BEGIN READER normal_derivative_parallel
theorem normal_derivative_parallel {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    {V : ∀ x : sphere (0 : E) 1, TangentSpace (𝓡 n) x} (q : sphere (0 : E) 1)
    (hV : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun y => TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y (V y)) q)
    (X : TangentSpace (𝓡 n) q) (a : ℝ) (ha : ambDeriv (n := n) V q X = a • (q : E)) :
    Curvature.metricCov (roundMetric (E := E) (n := n)) V q X = 0 := by
  apply injective_mvfderiv_subtypeVal_sphere
  rw [← projConn_eq_metricCov hV, ← dIncl, dIncl_projConn, ha]
  simp [Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero]
-- END READER normal_derivative_parallel


-- BEGIN READER ambient_acceleration
theorem ambient_acceleration (p u w : E) (c s : ℝ) :
    HasDerivAt (deriv (alongRay p u w c)) ((-c) • ((-sin s) • p + cos s • u)) s := by
  have h : deriv (alongRay p u w c) = fun t => (-c) • ray p u t :=
    funext (fun t => (along_ray_derivative p u w c t).deriv)
  rw [h]
  exact (((hasDerivAt_cos s).smul_const p).add ((hasDerivAt_sin s).smul_const u)).const_smul (-c)
-- END READER ambient_acceleration

-- BEGIN READER mixed_at_center
theorem mixed_at_center (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (v : E)
    (diagonal : ∀ X, B X X = 0)
    (commutator : ∀ X Y, B X Y - B Y X = ⟪Y, v⟫ • X - ⟪X, v⟫ • Y) (X Y : E) :
    B X Y = (1 / 2 : ℝ) • (⟪Y, v⟫ • X - ⟪X, v⟫ • Y) := by
  have sum : B X Y + B Y X = 0 := by
    rw [add_comm]
    simpa only [map_add, LinearMap.add_apply, diagonal, zero_add, add_zero] using diagonal (X + Y)
  rw [← commutator]
  have flip : B Y X = -(B X Y) := eq_neg_of_add_eq_zero_right sum
  rw [flip]
  module
-- END READER mixed_at_center


end RicciFlow.Geometry.RoundRadialField

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RadialOriginCurvature

/-! # Actual Ricci tensor of a smooth radial metric

Contraction uses the trace of the actual curvature endomorphism. No arbitrary
coordinate frame is assumed orthonormal.
-/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff InnerProductSpace

namespace DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem radialOriginMetric_riemannOp
    (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1)
    (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0) (x u v w : E) :
    let s := ‖x‖ ^ 2
    let K := radialOriginTangentialRmCoeff A s
    let L := radialOriginRadialRmCoeff A s
    let J := radialOriginMixedRmCoeff A s
    let Q := radialOriginQuotient A s
    riemannOp (LeviCivita (radialOriginMetric A hA h0 hne)) x u v w =
      (A s ^ 2)⁻¹ • ((K * ⟪v, w⟫_ℝ + J * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ) • u -
        (K * ⟪u, w⟫_ℝ + J * ⟪x, u⟫_ℝ * ⟪x, w⟫_ℝ) • v +
        ((J - Q * L) * (⟪x, u⟫_ℝ * ⟪v, w⟫_ℝ - ⟪x, v⟫_ℝ * ⟪u, w⟫_ℝ)) • x) := by
  let g := radialOriginMetric A hA h0 hne (E := E)
  have hinj : Function.Injective (g.inner x) := by
    intro a b hab
    by_contra hn
    have hp := g.pos x (a - b) (sub_ne_zero.mpr hn)
    have hz : g.inner x (a - b) (a - b) = 0 := by
      have hf : g.inner x (a - b) = 0 := by rw [map_sub, hab, sub_self]
      rw [hf]
      rfl
    linarith
  dsimp only
  apply hinj
  ext z
  change E at z
  rw [g.symm x _ z]
  change g.inner x z (riemannOp (LeviCivita g) x u v w) = _
  rw [← rm04_eq_inner_riem (I := 𝓘(ℝ, E)) g x u v w z,
    radialOriginMetric_rm A hA h0 hne x u v w z]
  rw [radialOriginMetric_inner (E := E) A hA h0 hne x _ z,
    radialOriginBilinearField_apply]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left,
    inner_add_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm w x]
  have hn := hne (‖x‖ ^ 2) (sq_nonneg _)
  have hQ := mul_radialOriginQuotient h0 (‖x‖ ^ 2)
  have hJ := mul_radialOriginMixedRmCoeff hA h0 (‖x‖ ^ 2)
  field_simp
  linear_combination radialOriginQuotient A (‖x‖ ^ 2) *
    (⟪x, u⟫_ℝ * ⟪v, w⟫_ℝ - ⟪x, v⟫_ℝ * ⟪u, w⟫_ℝ) * ⟪x, z⟫_ℝ *
    (radialOriginRadialRmCoeff A (‖x‖ ^ 2) * hQ - hJ)

/-- The actual Ricci contraction at every point, in every finite dimension. -/
theorem radialOriginMetric_ricci
    (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1)
    (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0) (x v w : E) :
    let s := ‖x‖ ^ 2
    let d := (Module.finrank ℝ E : ℝ)
    ricciTensor (radialOriginMetric A hA h0 hne) x v w =
      (radialOriginRadialRmCoeff A s +
        (d - 2) * radialOriginTangentialRmCoeff A s / A s ^ 2) * ⟪v, w⟫_ℝ +
      ((d - 2) * radialOriginMixedRmCoeff A s +
        radialOriginQuotient A s * radialOriginRadialRmCoeff A s) / A s ^ 2 *
          ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ := by
  let s := ‖x‖ ^ 2
  let K := radialOriginTangentialRmCoeff A s
  let L := radialOriginRadialRmCoeff A s
  let J := radialOriginMixedRmCoeff A s
  let Q := radialOriginQuotient A s
  let P := A s ^ 2
  let g := radialOriginMetric A hA h0 hne (E := E)
  let ix : E →ₗ[ℝ] ℝ := (innerSL ℝ x).toLinearMap
  let iw : E →ₗ[ℝ] ℝ := (innerSL ℝ w).toLinearMap
  let R : E →ₗ[ℝ] E := ricciEndo g x v w
  have heq : R = P⁻¹ •
      ((K * ⟪v, w⟫_ℝ + J * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ) • LinearMap.id -
        (K • iw + (J * ⟪x, w⟫_ℝ) • ix).smulRight v +
        ((J - Q * L) • (⟪v, w⟫_ℝ • ix - ⟪x, v⟫_ℝ • iw)).smulRight x) := by
    ext u
    have hr := radialOriginMetric_riemannOp A hA h0 hne x u v w
    change E at u
    change riemannOp (LeviCivita g) x u v w = P⁻¹ •
      ((K * ⟪v, w⟫_ℝ + J * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ) • u -
        (K * ⟪w, u⟫_ℝ + (J * ⟪x, w⟫_ℝ) * ⟪x, u⟫_ℝ) • v +
        ((J - Q * L) * (⟪v, w⟫_ℝ * ⟪x, u⟫_ℝ - ⟪x, v⟫_ℝ * ⟪w, u⟫_ℝ)) • x)
    simpa only [s, K, L, J, Q, P, real_inner_comm w u,
      mul_assoc, mul_comm, mul_left_comm] using hr
  rw [ricciTensor_apply (I := 𝓘(ℝ, E)) g x v w]
  change LinearMap.trace ℝ E R = _
  rw [heq]
  rw [map_smul, map_add, map_sub, map_smul, LinearMap.trace_id,
    LinearMap.trace_smulRight, LinearMap.trace_smulRight]
  change P⁻¹ *
    ((K * ⟪v, w⟫_ℝ + J * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ) * (Module.finrank ℝ E : ℝ) -
      (K * ⟪w, v⟫_ℝ + (J * ⟪x, w⟫_ℝ) * ⟪x, v⟫_ℝ) +
      (J - Q * L) * (⟪v, w⟫_ℝ * ⟪x, x⟫_ℝ - ⟪x, v⟫_ℝ * ⟪w, x⟫_ℝ)) = _
  have hn : A s ≠ 0 := hne s (sq_nonneg _)
  have hQ := mul_radialOriginQuotient h0 s
  have hJ := mul_radialOriginMixedRmCoeff hA h0 s
  dsimp only [s, K, L, J, Q, P] at *
  simp only [real_inner_self_eq_norm_sq, real_inner_comm w v, real_inner_comm w x]
  field_simp
  linear_combination -⟪w, v⟫_ℝ *
    (radialOriginRadialRmCoeff A (‖x‖ ^ 2) * hQ - hJ)

end DifferentialGeometry.Geometry.Riemannian

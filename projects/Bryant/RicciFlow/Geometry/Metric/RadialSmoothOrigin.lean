/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.DSlope.Smooth
import DifferentialGeometry.Geometry.Metric.RadialField
import DifferentialGeometry.Geometry.Metric.Euclidean.Construction

/-! # Smooth radial metrics from squared-radius profiles

A globally smooth scalar profile `A`, with `A 0 = 1` and no zero on the
nonnegative half-line, gives an actual smooth positive metric. Away from the
origin its warping function is `r * A (r^2)`. At the origin the metric equals
the ambient inner product. This constructor asserts neither a soliton equation
nor existence of a profile solving a singular ODE.
-/

noncomputable section
open scoped InnerProductSpace ContDiff Manifold

namespace DifferentialGeometry.Geometry.Riemannian

/-- Smoothly filled coefficient `(1 - A(s)^2) / s`. The canonical divided
difference supplies its derivative value at zero. -/
def radialOriginQuotient (A : ℝ → ℝ) : ℝ → ℝ :=
  dslope (fun s => 1 - A s ^ 2) 0

theorem contDiff_radialOriginQuotient {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (radialOriginQuotient A) :=
  (contDiff_const.sub (hA.pow 2)).dslope 0

theorem mul_radialOriginQuotient {A : ℝ → ℝ} (h0 : A 0 = 1) (s : ℝ) :
    s * radialOriginQuotient A s = 1 - A s ^ 2 := by
  have h := sub_smul_dslope (fun t : ℝ => (1 : ℝ) - A t ^ 2) 0 s
  simpa only [radialOriginQuotient, sub_zero, smul_eq_mul, h0, one_pow, sub_self, sub_zero] using h

theorem radialOriginQuotient_zero {A : ℝ → ℝ}
    (hA : DifferentiableAt ℝ A 0) (h0 : A 0 = 1) :
    radialOriginQuotient A 0 = -2 * deriv A 0 := by
  rw [radialOriginQuotient, dslope_same]
  have h := ((hasDerivAt_const 0 (1 : ℝ)).sub (hA.hasDerivAt.pow 2)).deriv
  change deriv ((fun _ : ℝ => (1 : ℝ)) - A ^ 2) 0 = _
  rw [h, h0]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual Cartesian Gram field with radial eigenvalue one. -/
def radialOriginBilinearField (A : ℝ → ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  let b : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  A (‖x‖ ^ 2) ^ 2 • b +
    radialOriginQuotient A (‖x‖ ^ 2) • (innerSL ℝ x).smulRight (innerSL ℝ x)

theorem radialOriginBilinearField_apply (A : ℝ → ℝ) (x v w : E) :
    radialOriginBilinearField A x v w = A (‖x‖ ^ 2) ^ 2 * ⟪v, w⟫_ℝ +
      radialOriginQuotient A (‖x‖ ^ 2) * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ := by
  change A (‖x‖ ^ 2) ^ 2 * ⟪v, w⟫_ℝ +
    radialOriginQuotient A (‖x‖ ^ 2) * (⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ) = _
  ring

theorem radialOriginBilinearField_zero {A : ℝ → ℝ} (h0 : A 0 = 1) :
    radialOriginBilinearField A (0 : E) = innerSL ℝ := by
  ext v w
  change radialOriginBilinearField A 0 v w = ⟪v, w⟫_ℝ
  simp [radialOriginBilinearField_apply, h0]

theorem radialOriginBilinearField_symm (A : ℝ → ℝ) (x v w : E) :
    radialOriginBilinearField A x v w = radialOriginBilinearField A x w v := by
  simp only [radialOriginBilinearField_apply, real_inner_comm v w]
  ring

theorem contDiff_radialOriginBilinearField {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (radialOriginBilinearField A : E → E →L[ℝ] E →L[ℝ] ℝ) := by
  let : IsBoundedSMul ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ)
  have hn : ContDiff ℝ ∞ (fun x : E => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have hi : ContDiff ℝ ∞ (fun x : E => innerSL ℝ x) := (innerSL ℝ).contDiff
  let b : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  change ContDiff ℝ ∞ (fun x : E =>
    A (‖x‖ ^ 2) ^ 2 • b +
    radialOriginQuotient A (‖x‖ ^ 2) • (innerSL ℝ x).smulRight (innerSL ℝ x))
  exact ((hA.comp hn).pow 2 |>.smul contDiff_const).add
    (((contDiff_radialOriginQuotient hA).comp hn).smul (hi.smulRight hi))

/-- Identification with the polar radial field is only asserted off the
origin: the old polar field totalizes to zero there. -/
theorem radialOriginBilinearField_eq_radialBilinearField {A : ℝ → ℝ}
    (h0 : A 0 = 1) {x : E} (hx : x ≠ 0) :
    radialOriginBilinearField A x = radialBilinearField (fun r => r * A (r ^ 2)) x := by
  ext v w
  rw [radialOriginBilinearField_apply, radialBilinearField_apply]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hQ := mul_radialOriginQuotient h0 (‖x‖ ^ 2)
  field_simp
  linear_combination ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ * hQ

theorem radialOriginBilinearField_pos {A : ℝ → ℝ} (h0 : A 0 = 1)
    (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0) (x v : E) (hv : v ≠ 0) :
    0 < radialOriginBilinearField A x v v := by
  by_cases hx : x = 0
  · subst x
    rw [radialOriginBilinearField_zero h0]
    exact real_inner_self_pos.mpr hv
  · rw [radialOriginBilinearField_eq_radialBilinearField h0 hx]
    exact radialBilinearField_pos hx
      (mul_ne_zero (norm_ne_zero_iff.mpr hx) (hne _ (sq_nonneg _))) hv

theorem radialOriginBilinearField_radial {A : ℝ → ℝ} (h0 : A 0 = 1) (x v : E) :
    radialOriginBilinearField A x x v = ⟪x, v⟫_ℝ := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [radialOriginBilinearField_eq_radialBilinearField h0 hx,
      radialBilinearField_radial]

theorem radialOriginBilinearField_tangential (A : ℝ → ℝ) (x w : E) {v : E}
    (hv : ⟪x, v⟫_ℝ = 0) :
    radialOriginBilinearField A x v w = A (‖x‖ ^ 2) ^ 2 * ⟪v, w⟫_ℝ := by
  simp [radialOriginBilinearField_apply, hv]

theorem radialOriginBilinearField_linearIsometry
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E →ₗᵢ[ℝ] F) (A : ℝ → ℝ) (x v w : E) :
    radialOriginBilinearField A (L x) (L v) (L w) = radialOriginBilinearField A x v w := by
  simp only [radialOriginBilinearField_apply, L.norm_map, L.inner_map_map]

variable [FiniteDimensional ℝ E]

/-- Actual smooth metric from a smooth squared-radius profile. This is a
sufficient global constructor, not a local-to-global extension theorem. -/
def radialOriginMetric (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1)
    (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0) : SmoothRiemannianMetric 𝓘(ℝ, E) E :=
  smoothMetricOfBilinearField (radialOriginBilinearField A)
    (radialOriginBilinearField_symm A) (radialOriginBilinearField_pos h0 hne)
    (contDiff_radialOriginBilinearField hA)

theorem radialOriginMetric_inner (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1)
    (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0) (x v w : E) :
    (radialOriginMetric A hA h0 hne).inner x v w = radialOriginBilinearField A x v w :=
  smoothMetricOfBilinearField_inner _ _ _ _ x v w

/-- The normalization `A 0 = 1` fixes the actual origin metric. -/
theorem radialOriginMetric_inner_zero (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (h0 : A 0 = 1) (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0) (v w : E) :
    (radialOriginMetric A hA h0 hne).inner 0 v w = ⟪v, w⟫_ℝ := by
  rw [radialOriginMetric_inner, radialOriginBilinearField_zero h0]
  rfl

theorem radialOriginMetric_linearIsometryEquiv (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (h0 : A 0 = 1) (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0)
    (L : E ≃ₗᵢ[ℝ] E) (x v w : E) :
    (radialOriginMetric A hA h0 hne).inner (L x) (L v) (L w) =
      (radialOriginMetric A hA h0 hne).inner x v w := by
  simp only [radialOriginMetric_inner]
  exact radialOriginBilinearField_linearIsometry L.toLinearIsometry A x v w

end DifferentialGeometry.Geometry.Riemannian

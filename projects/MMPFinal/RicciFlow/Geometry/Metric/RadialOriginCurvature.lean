/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RadialOriginCurvatureCoefficients
import RicciFlow.Geometry.Curvature.EuclideanRegularity
import RicciFlow.Geometry.Curvature.IsotropicRicci
import DifferentialGeometry.Geometry.Metric.RadialCurvature
import DifferentialGeometry.Geometry.Curvature.Metric.ConstantRicci

/-! # Actual curvature of the smooth radial metric, including its origin

The punctured radial curvature calculation extends by continuity after its
coefficients have been smoothly filled. No soliton equation or curvature
normalization is assumed in the calculation.
-/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open Filter Set
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem radialOriginMetric_rm_punctured
    (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1)
    (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0) (x u v w z : E) (hx : x ≠ 0) :
    metricRm04StandardAt (radialOriginMetric A hA h0 hne) x u v w z =
      radialOriginTangentialRmCoeff A (‖x‖ ^ 2) *
        (⟪u, z⟫_ℝ * ⟪v, w⟫_ℝ - ⟪u, w⟫_ℝ * ⟪v, z⟫_ℝ) +
      radialOriginMixedRmCoeff A (‖x‖ ^ 2) *
        (⟪x, u⟫_ℝ * ⟪x, z⟫_ℝ * ⟪v, w⟫_ℝ +
          ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ * ⟪u, z⟫_ℝ -
          ⟪x, u⟫_ℝ * ⟪x, w⟫_ℝ * ⟪v, z⟫_ℝ -
          ⟪x, v⟫_ℝ * ⟪x, z⟫_ℝ * ⟪u, w⟫_ℝ) := by
  let g := radialOriginMetric A hA h0 hne (E := E)
  have hg : (fun y : E => tangentBilinearFormToModel y (g.inner y)) =ᶠ[𝓝 x]
      radialBilinearField (radialProfileWarping A) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    ext a b
    change g.inner y a b = _
    rw [radialOriginMetric_inner, radialOriginBilinearField_eq_radialBilinearField h0 hy]
    rfl
  have hw : ContDiff ℝ ∞ (radialProfileWarping A) :=
    contDiff_id.mul (hA.comp (contDiff_id.pow 2))
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hwne : radialProfileWarping A ‖x‖ ≠ 0 :=
    mul_ne_zero hn (hne _ (sq_nonneg _))
  have hr := metricRm04StdAt_radialBilinearField g hg hw hx hwne u v w z
  have hC : radialProfileSlope A 0 = 1 := by simp [radialProfileSlope, h0]
  have hQ := mul_radialOriginQuotient hC (‖x‖ ^ 2)
  have hT : radialProfileWarping A ‖x‖ ^ 2 *
      (1 - deriv (radialProfileWarping A) ‖x‖ ^ 2) / ‖x‖ ^ 4 =
      radialOriginTangentialRmCoeff A (‖x‖ ^ 2) := by
    rw [deriv_radialProfileWarping hA]
    dsimp only [radialProfileWarping, radialOriginTangentialRmCoeff]
    field_simp
    linear_combination -A (‖x‖ ^ 2) ^ 2 * hQ
  have hR : -radialProfileWarping A ‖x‖ *
      deriv (deriv (radialProfileWarping A)) ‖x‖ / ‖x‖ ^ 2 =
      radialOriginRadialRmCoeff A (‖x‖ ^ 2) := by
    rw [deriv_deriv_radialProfileWarping hA]
    dsimp only [radialProfileWarping, radialOriginRadialRmCoeff]
    field_simp
  have hM : (radialOriginRadialRmCoeff A (‖x‖ ^ 2) -
      radialOriginTangentialRmCoeff A (‖x‖ ^ 2)) / ‖x‖ ^ 2 =
      radialOriginMixedRmCoeff A (‖x‖ ^ 2) := by
    rw [← mul_radialOriginMixedRmCoeff hA h0]
    field_simp
  dsimp only at hr
  rw [hT, hR, hM] at hr
  exact hr

/-- The full actual covariant curvature tensor, with smooth coefficients at
every point. The vectors are ordinary Euclidean model tangent vectors. -/
theorem radialOriginMetric_rm
    (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1)
    (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0) (x u v w z : E) :
    metricRm04StandardAt (radialOriginMetric A hA h0 hne) x u v w z =
      radialOriginTangentialRmCoeff A (‖x‖ ^ 2) *
        (⟪u, z⟫_ℝ * ⟪v, w⟫_ℝ - ⟪u, w⟫_ℝ * ⟪v, z⟫_ℝ) +
      radialOriginMixedRmCoeff A (‖x‖ ^ 2) *
        (⟪x, u⟫_ℝ * ⟪x, z⟫_ℝ * ⟪v, w⟫_ℝ +
          ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ * ⟪u, z⟫_ℝ -
          ⟪x, u⟫_ℝ * ⟪x, w⟫_ℝ * ⟪v, z⟫_ℝ -
          ⟪x, v⟫_ℝ * ⟪x, z⟫_ℝ * ⟪u, w⟫_ℝ) := by
  cases subsingleton_or_nontrivial E with
  | inl hs =>
    have hz : z = 0 := Subsingleton.elim _ _
    rw [rm04_eq_inner_riem (I := 𝓘(ℝ, E)) (radialOriginMetric A hA h0 hne) x u v w z]
    simp only [hz, inner_zero_right, mul_zero, zero_mul, sub_zero, add_zero]
    exact congrArg (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ =>
      L (riemannOp (Connection.LeviCivita (radialOriginMetric A hA h0 hne)) x u v w))
      ((radialOriginMetric A hA h0 hne).inner x).map_zero
  | inr hn =>
    have heq := radialOriginMetric_rm_punctured (E := E) A hA h0 hne
    have hOn : EqOn
        (fun y : E => metricRm04StandardAt (radialOriginMetric A hA h0 hne) y u v w z)
        (fun y : E => radialOriginTangentialRmCoeff A (‖y‖ ^ 2) *
          (⟪u, z⟫_ℝ * ⟪v, w⟫_ℝ - ⟪u, w⟫_ℝ * ⟪v, z⟫_ℝ) +
          radialOriginMixedRmCoeff A (‖y‖ ^ 2) *
          (⟪y, u⟫_ℝ * ⟪y, z⟫_ℝ * ⟪v, w⟫_ℝ +
            ⟪y, v⟫_ℝ * ⟪y, w⟫_ℝ * ⟪u, z⟫_ℝ -
            ⟪y, u⟫_ℝ * ⟪y, w⟫_ℝ * ⟪v, z⟫_ℝ -
            ⟪y, v⟫_ℝ * ⟪y, z⟫_ℝ * ⟪u, w⟫_ℝ)) {0}ᶜ :=
      fun y hy => heq y u v w z hy
    have hcT := (contDiff_radialOriginTangentialRmCoeff hA).continuous.comp
      (continuous_norm.pow 2 : Continuous (fun y : E => ‖y‖ ^ 2))
    have hcM := (contDiff_radialOriginMixedRmCoeff hA).continuous.comp
      (continuous_norm.pow 2 : Continuous (fun y : E => ‖y‖ ^ 2))
    apply hOn.closure (contDiff_metricRm04StandardAt_euclidean _ u v w z).continuous
      (by fun_prop)
    rw [(dense_compl_singleton (0 : E)).closure_eq]
    trivial

theorem radialOriginMetric_rm_zero
    (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1)
    (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0) (u v w z : E) :
    metricRm04StandardAt (radialOriginMetric A hA h0 hne) 0 u v w z =
      (-6 * deriv A 0) *
        (⟪u, z⟫_ℝ * ⟪v, w⟫_ℝ - ⟪u, w⟫_ℝ * ⟪v, z⟫_ℝ) := by
  rw [radialOriginMetric_rm]
  simp [radialOriginTangentialRmCoeff_zero hA h0]

/-- The actual origin Ricci tensor in every finite dimension, including zero. -/
theorem radialOriginMetric_ricci_zero
    (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1)
    (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0) (v w : E) :
    ricciTensor (radialOriginMetric A hA h0 hne) 0 v w =
      -6 * ((Module.finrank ℝ E : ℝ) - 1) * deriv A 0 * ⟪v, w⟫_ℝ := by
  by_cases hd : Module.finrank ℝ E = 0
  · have hv : v = 0 := (finrank_zero_iff_forall_zero.mp hd) v
    simp only [hv, inner_zero_left, mul_zero]
    exact congrArg (fun L => L w) (ricciTensor (radialOriginMetric A hA h0 hne) 0).map_zero
  · let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
    have hRm (a b c d : E) :
        metricRm04StandardAt (radialOriginMetric A hA h0 hne) 0 a b c d =
        (-6 * deriv A 0) *
          ((radialOriginMetric A hA h0 hne).inner 0 b c *
            (radialOriginMetric A hA h0 hne).inner 0 a d -
           (radialOriginMetric A hA h0 hne).inner 0 a c *
            (radialOriginMetric A hA h0 hne).inner 0 b d) := by
      rw [radialOriginMetric_rm_zero]
      simp only [radialOriginMetric_inner_zero]
      ring
    rw [ricci_of_rm _ 0 (-6 * deriv A 0) hRm v w, radialOriginMetric_inner_zero]
    ring

/-- Actual scalar curvature is determined by the first squared-radius profile
derivative; no curvature value is supplied as an assumption. -/
theorem radialOriginMetric_scalar_zero
    (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1)
    (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0) :
    metricScalarAt (radialOriginMetric A hA h0 hne :
      SmoothRiemannianMetric 𝓘(ℝ, E) E) 0 =
      -6 * (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * deriv A 0 := by
  have h := metricScalarAt_eq_finrank_mul_of_ricci_eq_smul
    (radialOriginMetric A hA h0 hne : SmoothRiemannianMetric 𝓘(ℝ, E) E) 0
    (c := -6 * ((Module.finrank ℝ E : ℝ) - 1) * deriv A 0) (by
      intro v w
      rw [radialOriginMetric_inner_zero (E := E) A hA h0 hne v w]
      exact radialOriginMetric_ricci_zero (E := E) A hA h0 hne v w)
  rw [h]
  ring

theorem radialOriginMetric_scalar_zero_eq_one
    (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1)
    (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0) (hdim : Module.finrank ℝ E = 3)
    (hderiv : deriv A 0 = -(1 / 36 : ℝ)) :
    metricScalarAt (radialOriginMetric A hA h0 hne :
      SmoothRiemannianMetric 𝓘(ℝ, E) E) 0 = 1 := by
  rw [radialOriginMetric_scalar_zero, hdim, hderiv]
  norm_num

end DifferentialGeometry.Geometry.Riemannian

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.FlatteningGrowth
import DifferentialGeometry.Geometry.Metric.Euclidean
import DifferentialGeometry.Geometry.Metric.Pullback.Composition
import DifferentialGeometry.Geometry.Metric.Conformal.OfContDiff

/-! # The global smooth diffeomorphism to flat normal coordinates

The squared-radius map has a nonzero derivative at the origin, so its inverse yields a
smooth formula for the inverse coordinate map through the tip. The differential is evaluated
against the actual Cartesian Gram form of the rotational metric.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian
namespace BryantBlueprint.Flattening

variable {A : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Forward Cartesian flattening map in global normal coordinates. -/
def cartesian (A : ℝ → ℝ) (x : E) : E := scale A (‖x‖ ^ 2) • x

/-- Inverse using the inverse squared-radius coordinate. -/
def invCartesian (A : ℝ → ℝ) (y : E) : E :=
  (scale A (Function.invFun (radiusSq A) (‖y‖ ^ 2)))⁻¹ • y

/-- The Euclidean norm of the flattening is exactly the flat polar radius. -/
theorem norm_cartesian (A : ℝ → ℝ) (x : E) : ‖cartesian A x‖ = radius A ‖x‖ := by
  simp [cartesian, radius, norm_smul, Real.norm_eq_abs, abs_of_pos (scale_pos A _), mul_comm]

private theorem norm_sq_cartesian (A : ℝ → ℝ) (x : E) :
    ‖cartesian A x‖ ^ 2 = radiusSq A (‖x‖ ^ 2) := by
  rw [norm_cartesian, radius, mul_pow]
  rfl

private theorem smooth_radiusSq (hA : ContDiff ℝ ∞ A) (hp : ∀ t, 0 < A t) :
    ContDiff ℝ ∞ (radiusSq A) := contDiff_id.mul ((smooth_scale hA hp).pow 2)

private theorem range_radiusSq (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1) (hp : ∀ t, 0 < A t)
    (ht : Tendsto (radiusSq A) atTop atTop) {s : ℝ} (hs : 0 ≤ s) :
    s ∈ range (radiusSq A) := by
  have him := (smooth_radiusSq hA hp).continuous.continuousOn.image_Ici_of_monotoneOn
    ((strictMono_radiusSq hA h0 hp).monotone.monotoneOn (Ici 0)) ht
  rw [radiusSq_zero] at him
  obtain ⟨v, _, hv⟩ := (show s ∈ radiusSq A '' Ici 0 from by rw [him]; exact hs)
  exact ⟨v, hv⟩

private theorem smooth_invCartesian (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1) (hp : ∀ t, 0 < A t)
    (ht : Tendsto (radiusSq A) atTop atTop) : ContDiff ℝ ∞ (invCartesian A : E → E) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let I := Function.invFun (radiusSq A)
  have hsm : ContDiffAt ℝ ∞ I (‖y‖ ^ 2) := by
    obtain ⟨u, hu⟩ := range_radiusSq hA h0 hp ht (sq_nonneg ‖y‖)
    rw [← hu]
    have hd := (hasDeriv_radiusSq hA h0 hp u).hasFDerivAt_equiv
      (mul_pos (scale_pos A u) (factor_pos hp u)).ne'
    have hc := (smooth_radiusSq hA hp).contDiffAt (x := u)
    have he : ∀ᶠ t in 𝓝 u, I (radiusSq A t) = t :=
      Eventually.of_forall (Function.leftInverse_invFun (strictMono_radiusSq hA h0 hp).injective)
    exact (hc.to_localInverse hd (by simp)).congr_of_eventuallyEq
      ((hc.hasStrictFDerivAt' hd (by simp)).localInverse_unique he)
  exact (((smooth_scale hA hp).contDiffAt.comp y
    (hsm.comp y (contDiff_norm_sq ℝ).contDiffAt)).inv (scale_pos _ _).ne').smul contDiffAt_id

/-- Global diffeomorphism implementing the normalized change of radial coordinate. -/
def diffeomorph (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1) (hp : ∀ t, 0 < A t)
    (ht : Tendsto (radiusSq A) atTop atTop) : E ≃ₘ[ℝ] E where
  toEquiv :=
    { toFun := cartesian A
      invFun := invCartesian A
      left_inv := fun x => by
        have hinj := (strictMono_radiusSq hA h0 hp).injective
        rw [invCartesian, norm_sq_cartesian, Function.leftInverse_invFun hinj]
        exact inv_smul_smul₀ (scale_pos A _).ne' x
      right_inv := fun y => by
        let u := Function.invFun (radiusSq A) (‖y‖ ^ 2)
        have hu : radiusSq A u = ‖y‖ ^ 2 :=
          Function.invFun_eq (range_radiusSq hA h0 hp ht (sq_nonneg ‖y‖))
        have hn : ‖invCartesian A y‖ ^ 2 = u := by
          change ‖(scale A u)⁻¹ • y‖ ^ 2 = u
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (scale_pos A u)), mul_pow, ← hu]
          dsimp [radiusSq]
          field_simp [(scale_pos A u).ne']
        rw [cartesian, hn]
        exact smul_inv_smul₀ (scale_pos A u).ne' y }
  contMDiff_toFun := (((smooth_scale hA hp).comp (contDiff_norm_sq ℝ)).smul contDiff_id).contMDiff
  contMDiff_invFun := (smooth_invCartesian hA h0 hp ht).contMDiff

/-- The differential of the Cartesian radial map. -/
theorem differential_cartesian (hA : ContDiff ℝ ∞ A) (hp : ∀ t, 0 < A t) (x v : E) :
    fderiv ℝ (cartesian A : E → E) x v =
      scale A (‖x‖ ^ 2) • v +
        (2 * (scale A (‖x‖ ^ 2) * logScaleSlope A (‖x‖ ^ 2)) * ⟪x, v⟫_ℝ) • x := by
  have hh := ((hasDeriv_scale hA hp _).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt).smul (hasFDerivAt_id x)
  have hd := DFunLike.congr_fun hh.fderiv v
  change fderiv ℝ (cartesian A) x v = _ at hd
  rw [hd]
  simp only [Function.comp_apply, id_eq, add_apply,
    smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]
  ring_nf

private theorem inner_cartesian (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1) (hp : ∀ t, 0 < A t)
    (x v w : E) :
    ⟪fderiv ℝ (cartesian A) x v, fderiv ℝ (cartesian A) x w⟫_ℝ =
      factor A (‖x‖ ^ 2) ^ 2 * radialOriginBilinearField A x v w := by
  rw [differential_cartesian hA hp, differential_cartesian hA hp,
    radialOriginBilinearField_apply]
  let s := ‖x‖ ^ 2
  let k := scale A s
  let k' := k * logScaleSlope A s
  let u := factor A s
  have hk : u * A s = k := div_mul_cancel₀ _ (hp s).ne'
  have hr : k + 2 * s * k' = u := radial_eigenvalue h0 hp s
  have hQ := mul_radialOriginQuotient h0 s
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm v x]
  change k * (k * ⟪v, w⟫_ℝ) + k * (2 * k' * ⟪v, x⟫_ℝ * ⟪x, w⟫_ℝ) +
    (2 * k' * ⟪x, w⟫_ℝ * (k * ⟪v, x⟫_ℝ) + 2 * k' * ⟪x, w⟫_ℝ * (2 * k' * ⟪v, x⟫_ℝ * s)) =
    u ^ 2 * (A s ^ 2 * ⟪v, w⟫_ℝ + radialOriginQuotient A s * ⟪v, x⟫_ℝ * ⟪x, w⟫_ℝ)
  by_cases hx : x = 0
  · subst x
    simp only [inner_zero_left, inner_zero_right, mul_zero, zero_mul, add_zero]
    rw [← hk]
    ring
  · have hs : s ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
    have hcoeff : 4 * k * k' + 4 * s * k' ^ 2 = u ^ 2 * radialOriginQuotient A s := by
      apply mul_left_cancel₀ hs
      rw [show s * (u ^ 2 * radialOriginQuotient A s) = u ^ 2 * (1 - A s ^ 2) from by
        rw [← hQ]; ring]
      nlinarith [congrArg (fun z : ℝ => z ^ 2) hr, congrArg (fun z : ℝ => z ^ 2) hk]
    linear_combination (⟪v, x⟫_ℝ * ⟪x, w⟫_ℝ) * hcoeff +
      ⟪v, w⟫_ℝ * (congrArg (fun z : ℝ => z ^ 2) hk).symm

/-- The actual pullback of the Euclidean metric under the smooth flattening diffeomorphism,
with the conformal exponent written in the squared distance coordinate. -/
theorem pullback_euclidean [FiniteDimensional ℝ E] (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1)
    (hp : ∀ t, 0 < A t) (ht : Tendsto (radiusSq A) atTop atTop)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (he : ∀ x, φ x = Real.log (factor A (‖x‖ ^ 2))) :
    Diffeomorph.pullbackMetricCross (euclideanMetric (E := E)) (diffeomorph hA h0 hp ht) =
      conformalMetricOfContDiff (radialOriginMetric A hA h0 (fun s _ => (hp s).ne')) φ
        hφ.contMDiff := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [Diffeomorph.pullbackMetricCross_inner, euclideanMetric_inner,
    conformalMetricOfContDiff_inner, radialOriginMetric_inner A hA h0 (fun s _ => (hp s).ne') x v w,
    he x, two_mul, Real.exp_add,
    Real.exp_log (factor_pos hp _)]
  change @inner ℝ E _
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (cartesian A) x v)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (cartesian A) x w) = _
  rw [mfderiv_eq_fderiv, ← sq]
  exact inner_cartesian hA h0 hp x v w

end BryantBlueprint.Flattening

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.RegularizedRadius
import RicciFlow.Geometry.Metric.RadialSmoothOrigin
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz
import DifferentialGeometry.Geometry.Metric.CurveSpeed

/-! # Actual distance control for the origin-filled radial metric

Regularization handles the origin; the actual straight radial path gives the
matching upper bound. No uniform Euclidean metric comparison is assumed.
Proofs adapt independently checked revision0.69/0.70 feasibility evidence.
-/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open Set Filter
open scoped Manifold ContDiff Topology InnerProductSpace NNReal ENNReal
namespace DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial covector is controlled by the actual radial Gram form. -/
theorem radialOriginBilinearField_radial_covector_sq_le {A : ℝ → ℝ} (h0 : A 0 = 1) (x v : E) :
    ⟪x, v⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 * radialOriginBilinearField A x v v := by
  have hc : ⟪x, v⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 * ‖v‖ ^ 2 := by
    have hh := (sq_le_sq₀ (abs_nonneg ⟪x, v⟫_ℝ)
      (mul_nonneg (norm_nonneg x) (norm_nonneg v))).mpr (abs_real_inner_le_norm x v)
    simpa only [sq_abs, mul_pow] using hh
  have hQ := mul_radialOriginQuotient h0 (‖x‖ ^ 2)
  rw [radialOriginBilinearField_apply, real_inner_self_eq_norm_sq]
  nlinarith [mul_nonneg (sq_nonneg (A (‖x‖ ^ 2))) (sub_nonneg.mpr hc)]

variable [FiniteDimensional ℝ E]
/-- The regularized radius has derivative norm at most one for the actual metric. -/
theorem radialOriginMetric_regularized_radius_fderiv_bound (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (h0 : A 0 = 1) (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (x v : E) :
    ‖fderiv ℝ (fun z : E => Real.sqrt (‖z‖ ^ 2 + ε)) x v‖ ≤
      Real.sqrt ((radialOriginMetric A hA h0 hne).inner x v v) := by
  rw [(hasFDerivAt_sqrt_norm_sq_add hε x).fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  rw [radialOriginMetric_inner, Real.norm_eq_abs]
  have hg : 0 ≤ radialOriginBilinearField A x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (radialOriginBilinearField_pos h0 hne x v hv).le
  have hs : 0 < Real.sqrt (‖x‖ ^ 2 + ε) := Real.sqrt_pos.mpr (by positivity)
  have hb := radialOriginBilinearField_radial_covector_sq_le h0 x v
  have hs2 := Real.sq_sqrt (show 0 ≤ ‖x‖ ^ 2 + ε by positivity)
  have hg2 := Real.sq_sqrt hg
  have hm : |⟪x, v⟫_ℝ| ≤ Real.sqrt (‖x‖ ^ 2 + ε) *
      Real.sqrt (radialOriginBilinearField A x v v) := by
    apply (sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg hs.le (Real.sqrt_nonneg _))).mp
    rw [sq_abs, mul_pow, hs2, hg2]
    nlinarith [mul_nonneg hε.le hg]
  rw [abs_mul, abs_of_pos (inv_pos.mpr hs)]
  exact (inv_mul_le_iff₀ hs).mpr hm

/-- Actual Riemannian distance controls every smooth regularized radius. -/
theorem radialOriginMetric_regularized_radius_edist_le (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (h0 : A 0 = 1) (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (x y : E) :
    edist (Real.sqrt (‖x‖ ^ 2 + ε)) (Real.sqrt (‖y‖ ^ 2 + ε)) ≤
      riemannianEDistOf (radialOriginMetric A hA h0 hne) x y := by
  have hf : ContDiff ℝ 1 (fun z : E => Real.sqrt (‖z‖ ^ 2 + ε)) :=
    ((contDiff_norm_sq ℝ).add contDiff_const).sqrt (fun z => ne_of_gt (by positivity))
  have hb : ∀ (z : E) (v : TangentSpace 𝓘(ℝ, E) z),
      ‖(mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (fun z : E => Real.sqrt (‖z‖ ^ 2 + ε)) z v : ℝ)‖ ≤
        (1 : ℝ≥0) * Real.sqrt ((radialOriginMetric A hA h0 hne).inner z v v) := by
    intro z v
    rw [mfderiv_eq_fderiv]
    change ‖fderiv ℝ (fun z : E => Real.sqrt (‖z‖ ^ 2 + ε)) z v‖ ≤
      (1 : ℝ) * _
    simpa only [one_mul] using radialOriginMetric_regularized_radius_fderiv_bound A hA h0 hne hε z v
  simpa only [ENNReal.coe_one, one_mul] using
    Geometry.edist_map_le_of_metric_mfderiv_bound
      (radialOriginMetric A hA h0 hne) (C := 1) (by norm_num)
      (contMDiff_iff_contDiff.mpr hf) hb x y

/-- The actual radial norm is one-Lipschitz for the constructed Riemannian distance. -/
theorem radialOriginMetric_radius_edist_le (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (h0 : A 0 = 1) (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0) (x y : E) :
    edist ‖x‖ ‖y‖ ≤ riemannianEDistOf (radialOriginMetric A hA h0 hne) x y := by
  have hc : Continuous (fun ε : ℝ =>
      edist (Real.sqrt (‖x‖ ^ 2 + ε)) (Real.sqrt (‖y‖ ^ 2 + ε))) :=
    (Real.continuous_sqrt.comp (continuous_const.add continuous_id)).edist
      (Real.continuous_sqrt.comp (continuous_const.add continuous_id))
  have ht := hc.continuousAt.tendsto.mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hh := le_of_tendsto ht (show ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      edist (Real.sqrt (‖x‖ ^ 2 + ε)) (Real.sqrt (‖y‖ ^ 2 + ε)) ≤
        riemannianEDistOf (radialOriginMetric A hA h0 hne) x y from
    eventually_nhdsWithin_of_forall fun ε hε =>
      radialOriginMetric_regularized_radius_edist_le A hA h0 hne hε x y)
  simpa only [add_zero, Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (norm_nonneg y)] using hh

/-- The actual radial straight path bounds origin distance by the Euclidean radius. -/
theorem radialOriginMetric_edist_origin_le (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1)
    (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0) (x : E) :
    riemannianEDistOf (radialOriginMetric A hA h0 hne) 0 x ≤ ENNReal.ofReal ‖x‖ := by
  let g := radialOriginMetric (E := E) A hA h0 hne
  let γ : ℝ → E := fun t => t • x
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1) :=
    (show ContDiff ℝ 1 γ from contDiff_id.smul contDiff_const).contMDiff.contMDiffOn
  have hb := riemannianEDistOf_le_of_curve_speed_bound g zero_le_one hγ
    (C := ‖x‖) (fun t ht => ?_)
  · simpa only [γ, zero_smul, one_smul, sub_zero, ENNReal.ofReal_one, mul_one] using hb
  have hd : HasDerivAt γ x t := by
    simpa only [γ, id_eq, one_smul] using (hasDerivAt_id t).smul_const x
  rw [mfderiv_eq_fderiv]
  change Real.sqrt (g.inner (γ t) (fderiv ℝ γ t 1) (fderiv ℝ γ t 1)) ≤ ‖x‖
  rw [fderiv_apply_one_eq_deriv, hd.deriv]
  have hrad := radialOriginBilinearField_radial h0 (t • x) x
  have hh : g.inner (γ t) x x = ⟪x, x⟫_ℝ := by
    rw [radialOriginMetric_inner]
    change radialOriginBilinearField A (t • x) x x = _
    apply (mul_left_cancel₀ (ne_of_gt ht.1))
    simpa only [map_smul, smul_apply, smul_eq_mul,
      real_inner_smul_left] using hrad
  rw [hh, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg x)]


/-- The actual induced origin distance is exactly the physical radius. -/
theorem radialOriginMetric_edist_origin (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (h0 : A 0 = 1) (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0) (x : E) :
    riemannianEDistOf (radialOriginMetric A hA h0 hne) 0 x = ENNReal.ofReal ‖x‖ := by
  apply le_antisymm (radialOriginMetric_edist_origin_le A hA h0 hne x)
  have h := radialOriginMetric_radius_edist_le A hA h0 hne (0 : E) x
  simpa only [norm_zero, edist_dist, dist_zero_left, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg x)] using h

end DifferentialGeometry.Geometry.Riemannian

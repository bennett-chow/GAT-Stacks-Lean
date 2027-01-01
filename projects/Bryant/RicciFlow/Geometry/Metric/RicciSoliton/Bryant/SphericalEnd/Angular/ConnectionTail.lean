/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.ConnectionMetricJet
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.Interpolation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-! # A fixed reference metric from integrable angular speed

The zeroth derivative controls relative distortion. The first intrinsic
derivative controls the connection and hence the first fixed-reference jet.
-/

set_option autoImplicit false
noncomputable section
open Bundle Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

namespace BryantBlueprint.SphericalEnd
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompleteSpace E]
local notation "Metric" => SmoothRiemannianMetric I M
local notation "Fiber" => TangentSpace I
local notation "Field" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞)

private theorem tensor02Norm_zero (g : Metric) (h : Field 2) (x : M) :
    tensor02CovDerivNormWith 0 h g g x = √(normSq0S g x 2 (h x)) := by
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis g x
  exact tensor02CovDerivNormWith_eq_iterCov h g 0 basis
    (metricInverseInBasis_of_orthonormal g basis hON)

/-- Identify the velocity gradient in the connection variation formula with
the intrinsic jet norm used in the interpolation theorem. -/
theorem metricSpeedGradientNorm_eq_tensor02 (g : Metric) (h : Field 2) (x : M) :
    metricSpeedGradientNorm g h x = tensor02CovDerivNormWith 1 h g g x := by
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis g x
  exact (tensor02CovDerivNormWith_eq_iterCov h g 1 basis
    (metricInverseInBasis_of_orthonormal g basis hON)).symm

/-- The time integral of the speed bounds the distortion from the initial metric on a ray. -/
theorem metricUniformEquivalentOn_of_integrable_metricSpeed (g : ℝ → Metric) (h : ℝ → Field 2)
    {a : ℝ} {K : Set M} {e : ℝ → ℝ}
    (hderiv : ∀ t ≥ a, ∀ x v w,
      HasDerivAt (fun s => (g s).inner x v w) (h t x (vec2 v w)) t)
    (he : ∀ t ≥ a, 0 ≤ e t) (hint : IntegrableOn e (Ici a))
    (hbound : ∀ t ≥ a, ∀ x ∈ K, tensor02CovDerivNormWith 0 (h t) (g t) (g t) x ≤ e t) :
    ∀ b ≥ a, MetricUniformEquivalentOn K (g a) (g b) (Real.exp (∫ t in Ici a, e t)) := by
  have he' : 0 ≤ᵐ[volume.restrict (Ici a)] e := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht using he t ht
  intro b hab
  refine ⟨Real.one_le_exp (integral_nonneg_of_ae he'), fun x hx v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  let F := fun t : ℝ => Real.log ((g t).inner x v v)
  let dF := fun t : ℝ => h t x (vec2 v v) / (g t).inner x v v
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt F (dF t) t :=
    (hderiv t ht.1 x v v).log ((g t).pos x v hv).ne'
  have hb (t : ℝ) (ht : t ∈ Icc a b) : |dF t| ≤ e t := by
    rw [show dF t = _ from rfl, abs_div, abs_of_pos ((g t).pos x v hv)]
    apply (div_le_iff₀ ((g t).pos x v hv)).mpr
    have hcs := abs_apply_le_norm0S (g t) x 2 (h t x) (vec2 v v)
    have hlen : (∏ i : Fin 2, √((g t).inner x (vec2 v v i) (vec2 v v i))) =
        (g t).inner x v v := by
      simp [vec2, Real.sq_sqrt (metric_inner_self_nonneg ..)]
    rw [hlen, ← tensor02Norm_zero] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right (hbound t ht.1 x hx)
      (metric_inner_self_nonneg ..))
  have hIcc : IntegrableOn e (Icc a b) := hint.mono_set Icc_subset_Ici_self
  have hdisp := norm_sub_le_integral_of_norm_deriv_le_of_le hab
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    (ae_of_all _ fun t ht => by
      rw [(hd t (Ioo_subset_Icc_self ht)).deriv, Real.norm_eq_abs]
      exact hb t (Ioo_subset_Icc_self ht))
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab |>.mpr hIcc)
  have htail : (∫ t in a..b, e t) ≤ ∫ t in Ici a, e t := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_mono_set hint he' (.of_forall fun _ ht => ht.1.le)
  simpa only [Real.exp_neg] using exp_bounds_of_abs_log_sub_le ((g a).pos x v hv)
    ((g b).pos x v hv) (by simpa only [F, Real.norm_eq_abs] using hdisp.trans htail)

/-- For a family meeting the intrinsic interpolation estimates on a closed
manifold, one level furnishes a fixed background with a uniform first metric jet
on the entire remaining end. No initial angular marking is prescribed. -/
theorem exists_fixed_reference_first_jet_of_speed_rates [CompactSpace M] [I.Boundaryless]
    (g : ℝ → Metric) (h : ℝ → Field 2) {α : ℝ} (hα : 0 < α)
    (hderiv : ∀ᶠ t in atTop, ∀ x v w,
      HasDerivAt (fun s => (g s).inner x v w) (h t x (vec2 v w)) t)
    (hsmooth : ∀ᶠ t in atTop, ∀ (Y Z : ContMDiffSection I E ∞ (Fiber)), ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
        (fun p : ℝ × M => (g p.1).inner p.2 (Y p.2) (Z p.2)) (t, x))
    (h₀ : ∃ C > 0, ∀ᶠ s in atTop, ∀ x,
      s * tensor02CovDerivNormWith 0 (h s) (g s) (g s) x ≤ C * s ^ (-α))
    (hj : ∀ j : ℕ, 0 < j → ∃ B ≥ 0, ∀ᶠ s in atTop, ∀ x,
      s * tensor02CovDerivNormWith j (h s) (g s) (g s) x ≤ B) :
    ∃ a ≥ (1 : ℝ), ∃ C B : ℝ, ∀ b ≥ a,
      MetricUniformEquivalentOn univ (g a) (g b) C ∧
        MetricCovDerivOrderBoundOn univ 1 (g b) (g a) B := by
  obtain ⟨δ₀, hδ₀, C₀, hC₀, H₀⟩ := two_tensor_derivatives_integrable_rate g h hα h₀ hj 0
  obtain ⟨δ₁, hδ₁, C₁, _, H₁⟩ := two_tensor_derivatives_integrable_rate g h hα h₀ hj 1
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1 : ℝ)).and (hderiv.and (hsmooth.and (H₀.and H₁))))
  have ha' := zero_lt_one.trans_le (ha a le_rfl).1
  have hi (C δ : ℝ) (hδ : 0 < δ) : IntegrableOn (fun t : ℝ => C * t ^ (-1 - δ)) (Ici a) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      ((integrableOn_Ioi_rpow_of_lt (by linarith) ha').const_mul C)
  have heq := metricUniformEquivalentOn_of_integrable_metricSpeed (K := univ) g h
    (fun t ht => (ha t ht).2.1) (e := fun t : ℝ => C₀ * t ^ (-1 - δ₀))
    (fun t ht => mul_nonneg hC₀.le (Real.rpow_nonneg (ha'.le.trans ht) _))
    (hi C₀ δ₀ hδ₀) (fun t ht x _ => (ha t ht).2.2.2.1 x)
  have H := metricCovDerivOrderBoundOn_one_of_integrable_speedGradient g h
    (fun t ht => (ha t ht).2.1) (fun t ht => (ha t ht).2.2.1) heq
    (e := fun t : ℝ => C₁ * t ^ (-1 - δ₁)) (fun t ht x _ => by
      rw [metricSpeedGradientNorm_eq_tensor02]
      exact (ha t ht).2.2.2.2 x) (hi C₁ δ₁ hδ₁)
  exact ⟨a, (ha a le_rfl).1, _, _, fun b hb => ⟨heq b hb, H b hb⟩⟩

end BryantBlueprint.SphericalEnd

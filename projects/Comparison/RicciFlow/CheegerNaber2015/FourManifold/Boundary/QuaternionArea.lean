/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Boundary.SphereRotations
import Mathlib.Analysis.Quaternion

/-! # Comparison of round Riemannian area with Euclidean angular measure on the three-sphere -/

noncomputable section
open MeasureTheory Set Manifold Metric
open scoped Manifold ContDiff ENNReal Quaternion
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
local notation "S₃" => sphere (0 : V₄) 1
private local instance : Fact (Module.finrank ℝ V₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

private local instance : Nonempty S₃ := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort

private def quatLeft (a : ℍ) (ha : ‖a‖ = 1) : ℍ ≃ₗᵢ[ℝ] ℍ := by
  let L : ℍ →ₗᵢ[ℝ] ℍ := ⟨LinearMap.mulLeft ℝ a,fun x => by
    change ‖a*x‖ = ‖x‖; rw [norm_mul,ha,one_mul]⟩
  have hne : a ≠ 0 := by intro h; simp [h] at ha
  refine LinearIsometryEquiv.ofSurjective L fun x => ⟨a⁻¹*x,?_⟩
  change a*(a⁻¹*x) = x
  rw [mul_inv_cancel_left₀ hne]

private def quatRight (a : ℍ) (ha : ‖a‖ = 1) : ℍ ≃ₗᵢ[ℝ] ℍ := by
  let L : ℍ →ₗᵢ[ℝ] ℍ := ⟨LinearMap.mulRight ℝ a,fun x => by
    change ‖x*a‖ = ‖x‖; rw [norm_mul,ha,mul_one]⟩
  have hne : a ≠ 0 := by intro h; simp [h] at ha
  refine LinearIsometryEquiv.ofSurjective L fun x => ⟨x*a⁻¹,?_⟩
  change x*a⁻¹*a = x
  rw [mul_assoc,inv_mul_cancel₀ hne,mul_one]

private def sphereQuaternionProduct (a b : S₃) : S₃ :=
  let q := Quaternion.linearIsometryEquivTuple
  ⟨q (q.symm a.val * q.symm b.val),by
    rw [mem_sphere_zero_iff_norm,q.norm_map,norm_mul,q.symm.norm_map,q.symm.norm_map,
      mem_sphere_zero_iff_norm.mp a.property,mem_sphere_zero_iff_norm.mp b.property,one_mul]⟩

private theorem continuous_sphereQuaternionProduct :
    Continuous (Function.uncurry sphereQuaternionProduct) :=
  (Quaternion.linearIsometryEquivTuple.continuous.comp
    (((Quaternion.linearIsometryEquivTuple.symm.continuous.comp continuous_subtype_val).comp
      continuous_fst).mul ((Quaternion.linearIsometryEquivTuple.symm.continuous.comp
        continuous_subtype_val).comp continuous_snd))).subtype_mk _

/-- The intrinsic round volume on S³ and the angular measure in polar integration are
proportional. Quaternion multiplication gives a transitive family of orthogonal translations
in either argument, so a double integral computes the exact normalization by total masses. -/
theorem roundArea_mul_angular_eq (F : S₃ → ℝ≥0∞) (hF : Measurable F) :
    let μ := borelMetricVolume (roundMetric (n := 3) (E := V₄))
    let ν := (volume : Measure V₄).toSphere
    (∫⁻ a, F a ∂μ) * ν univ = (∫⁻ a, F a ∂ν) * μ univ := by
  let μ := borelMetricVolume (roundMetric (n := 3) (E := V₄))
  let ν := (volume : Measure V₄).toSphere
  let q := Quaternion.linearIsometryEquivTuple
  have hn (a : S₃) : ‖q.symm a.val‖ = 1 := q.symm.norm_map _ |>.trans
    (mem_sphere_zero_iff_norm.mp a.property)
  have hl (a : S₃) : (∫⁻ b, F (sphereQuaternionProduct a b) ∂μ) = ∫⁻ b, F b ∂μ := by
    let L := q.symm.trans ((quatLeft (q.symm a.val) (hn a)).trans q)
    exact (measurePreserving_sphereMap_round (n := 3) L).lintegral_comp hF
  have hr (b : S₃) : (∫⁻ a, F (sphereQuaternionProduct a b) ∂ν) = ∫⁻ a, F a ∂ν := by
    let L := q.symm.trans ((quatRight (q.symm b.val) (hn b)).trans q)
    exact (measurePreserving_sphereMap_angular L).lintegral_comp hF
  have hm : Measurable (Function.uncurry (fun a b => F (sphereQuaternionProduct a b))) :=
    hF.comp continuous_sphereQuaternionProduct.measurable
  have h := lintegral_lintegral_swap (μ := ν) (ν := μ) hm.aemeasurable
  simpa only [hl,hr,lintegral_const] using h

/-- A fixed numerical conversion between the source angular measure and intrinsic round area. -/
def roundToAngularAreaRatio : ℝ≥0∞ :=
  borelMetricVolume (roundMetric (n := 3) (E := V₄)) univ / (volume : Measure V₄).toSphere univ

theorem roundToAngularAreaRatio_ne_top : roundToAngularAreaRatio ≠ ⊤ := by
  apply ENNReal.div_ne_top
  · exact measure_ne_top _ _
  · exact (isOpen_univ.measure_ne_zero _ univ_nonempty)

theorem roundArea_eq_smul_angular :
    borelMetricVolume (roundMetric (n := 3) (E := V₄)) =
      roundToAngularAreaRatio • (volume : Measure V₄).toSphere := by
  ext s hs
  have h := roundArea_mul_angular_eq (s.indicator 1) (measurable_const.indicator hs)
  simp only [lintegral_indicator_one hs] at h
  rw [Measure.smul_apply,smul_eq_mul,roundToAngularAreaRatio]
  have h₀ : (volume : Measure V₄).toSphere univ ≠ 0 := isOpen_univ.measure_ne_zero _ univ_nonempty
  have hfin : (volume : Measure V₄).toSphere univ ≠ ⊤ := measure_ne_top _ _
  rw [mul_comm,div_eq_mul_inv,← mul_assoc,← div_eq_mul_inv]
  apply (ENNReal.eq_div_iff h₀ hfin).mpr
  convert h using 1
  ac_rfl

end DifferentialGeometry.FourManifold

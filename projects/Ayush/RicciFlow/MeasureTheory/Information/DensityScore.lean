/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.FiniteIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Actual logarithmic scores of smooth positive density families

The score is the derivative of the logarithm of the actual density. Centering
comes from normalization, and covariance comes from differentiation of the
actual integral. A chosen score is frozen before the new output is varied.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MeasureTheory
variable {X V : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Directional derivative of the log of an actual scalar density family. -/
def densityScore (k : V → X → ℝ) (p v : V) (y : X) : ℝ :=
  fderiv ℝ (fun z => Real.log (k z y)) p v

omit [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [SecondCountableTopology X] in
/-- The log score is the actual density derivative divided by its value. -/
theorem densityScore_eq {k : V → X → ℝ} {p : V} (v : V) (y : X)
    (hk : DifferentiableAt ℝ (fun z => k z y) p) (hp : 0 < k p y) :
    densityScore k p v y = (fderiv ℝ (fun z => k z y) p v) / k p y := by
  simp only [densityScore, fderiv.log hk (ne_of_gt hp),
    smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Differentiate the actual weighted average using the true parameter derivative. -/
theorem hasFDerivAt_density_average (μ : Measure X) [IsFiniteMeasure μ]
    {U : Set V} (hU : IsOpen U) (k : V → X → ℝ)
    (hk : ContinuousOn (Function.uncurry k) (U ×ˢ univ))
    (hD : ContinuousOn (fun z : V × X => fderiv ℝ (fun p => k p z.2) z.1)
      (U ×ˢ univ))
    (hd : ∀ p ∈ U, ∀ y, DifferentiableAt ℝ (fun z => k z y) p)
    (φ : X → ℝ) (hφ : Continuous φ) {p : V} (hp : p ∈ U) :
    HasFDerivAt (fun z => ∫ y, φ y * k z y ∂μ)
      (∫ y, φ y • fderiv ℝ (fun z => k z y) p ∂μ) p := by
  apply DifferentialGeometry.Integral.Measure.hasFDerivAt_integral_compactOn μ hU
    (fun z y => φ y * k z y) (fun z y => φ y • fderiv ℝ (fun w => k w y) z)
  · exact (hφ.comp continuous_snd).continuousOn.mul hk
  · exact (hφ.comp continuous_snd).continuousOn.smul hD
  · intro z hz y
    exact (hd z hz y).hasFDerivAt.const_mul (φ y)
  · exact hp

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [SecondCountableTopology X] [NormedSpace ℝ V] in
private theorem density_slice_continuous {U : Set V} {k : V → X → ℝ}
    (hk : ContinuousOn (Function.uncurry k) (U ×ˢ univ)) {p : V} (hp : p ∈ U) :
    Continuous (k p) :=
  hk.comp_continuous (continuous_const.prodMk continuous_id) (fun y => ⟨hp, mem_univ y⟩)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [SecondCountableTopology X] in
private theorem density_derivative_slice_continuous {U : Set V} {k : V → X → ℝ}
    (hD : ContinuousOn (fun z : V × X => fderiv ℝ (fun p => k p z.2) z.1)
      (U ×ˢ univ)) {p : V} (hp : p ∈ U) :
    Continuous (fun y => fderiv ℝ (fun z => k z y) p) :=
  hD.comp_continuous (continuous_const.prodMk continuous_id) (fun y => ⟨hp, mem_univ y⟩)

/-- Normalization of the actual densities forces the actual logarithmic score to be centered. -/
theorem integral_densityScore_eq_zero (μ : Measure X) [IsFiniteMeasure μ]
    {U : Set V} (hU : IsOpen U) (k : V → X → ℝ)
    (hk : ContinuousOn (Function.uncurry k) (U ×ˢ univ))
    (hD : ContinuousOn (fun z : V × X => fderiv ℝ (fun p => k p z.2) z.1)
      (U ×ˢ univ))
    (hd : ∀ p ∈ U, ∀ y, DifferentiableAt ℝ (fun z => k z y) p)
    (hpos : ∀ p ∈ U, ∀ y, 0 < k p y)
    (hnorm : ∀ p ∈ U, (∫ y, k p y ∂μ) = 1) {p : V} (hp : p ∈ U) (v : V) :
    (∫ y, densityScore k p v y ∂μ.withDensity (fun y => ENNReal.ofReal (k p y))) = 0 := by
  have havg := hasFDerivAt_density_average μ hU k hk hD hd (fun _ => 1) continuous_const hp
  simp only [one_mul, one_smul] at havg
  have heq : (fun z => ∫ y, k z y ∂μ) =ᶠ[𝓝 p] (fun _ => 1) := by
    filter_upwards [hU.mem_nhds hp] with z hz
    exact hnorm z hz
  have hc : HasFDerivAt (fun z => ∫ y, k z y ∂μ) 0 p :=
    (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) p).congr_of_eventuallyEq heq
  have hzero := havg.unique hc
  have hDi : Integrable (fun y => fderiv ℝ (fun z => k z y) p) μ :=
    (density_derivative_slice_continuous hD hp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_withDensity_eq_integral_toReal_smul
    (density_slice_continuous hk hp).measurable.ennreal_ofReal (by simp)]
  simp_rw [ENNReal.toReal_ofReal (hpos p hp _).le, smul_eq_mul,
    densityScore_eq v _ (hd p hp _) (hpos p hp _)]
  calc
    (∫ y, k p y * (fderiv ℝ (fun z => k z y) p v / k p y) ∂μ) =
        ∫ y, fderiv ℝ (fun z => k z y) p v ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      field_simp [ne_of_gt (hpos p hp y)]
    _ = (∫ y, fderiv ℝ (fun z => k z y) p ∂μ) v :=
      (ContinuousLinearMap.integral_apply hDi v).symm
    _ = 0 := by rw [hzero]; rfl

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [SecondCountableTopology X] in
/-- At a fixed parameter, the actual score is continuous in the sample variable. -/
theorem densityScore_continuous {U : Set V} {k : V → X → ℝ}
    (hk : ContinuousOn (Function.uncurry k) (U ×ˢ univ))
    (hD : ContinuousOn (fun z : V × X => fderiv ℝ (fun p => k p z.2) z.1)
      (U ×ˢ univ)) {p : V} (hp : p ∈ U)
    (hd : ∀ y, DifferentiableAt ℝ (fun z => k z y) p)
    (hpos : ∀ y, 0 < k p y) (v : V) : Continuous (densityScore k p v) := by
  have heq : densityScore k p v = fun y => fderiv ℝ (fun z => k z y) p v / k p y := by
    funext y
    exact densityScore_eq v y (hd y) (hpos y)
  rw [heq]
  exact ((density_derivative_slice_continuous hD hp).clm_apply continuous_const).div
    (density_slice_continuous hk hp) (fun y => ne_of_gt (hpos y))

/-- The actual positive-density expectation has the actual parameter derivative. -/
theorem hasFDerivAt_integral_density (μ : Measure X) [IsFiniteMeasure μ]
    {U : Set V} (hU : IsOpen U) (k : V → X → ℝ)
    (hk : ContinuousOn (Function.uncurry k) (U ×ˢ univ))
    (hD : ContinuousOn (fun z : V × X => fderiv ℝ (fun p => k p z.2) z.1)
      (U ×ˢ univ))
    (hd : ∀ p ∈ U, ∀ y, DifferentiableAt ℝ (fun z => k z y) p)
    (hpos : ∀ p ∈ U, ∀ y, 0 < k p y)
    (φ : X → ℝ) (hφ : Continuous φ) {p : V} (hp : p ∈ U) :
    HasFDerivAt (fun z => ∫ y, φ y ∂μ.withDensity (fun y => ENNReal.ofReal (k z y)))
      (∫ y, φ y • fderiv ℝ (fun z => k z y) p ∂μ) p := by
  apply (hasFDerivAt_density_average μ hU k hk hD hd φ hφ hp).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hp] with z hz
  rw [integral_withDensity_eq_integral_toReal_smul
    (density_slice_continuous hk hz).measurable.ennreal_ofReal (by simp)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [ENNReal.toReal_ofReal (hpos z hz y).le, smul_eq_mul, mul_comm]

/-- Differentiate an actual density expectation: its directional derivative is covariance
with the centered actual logarithmic score. The test is fixed in the parameter. -/
theorem density_integral_directional_eq_covariance (μ : Measure X) [IsFiniteMeasure μ]
    {U : Set V} (hU : IsOpen U) (k : V → X → ℝ)
    (hk : ContinuousOn (Function.uncurry k) (U ×ˢ univ))
    (hD : ContinuousOn (fun z : V × X => fderiv ℝ (fun p => k p z.2) z.1)
      (U ×ˢ univ))
    (hd : ∀ p ∈ U, ∀ y, DifferentiableAt ℝ (fun z => k z y) p)
    (hpos : ∀ p ∈ U, ∀ y, 0 < k p y)
    (hnorm : ∀ p ∈ U, (∫ y, k p y ∂μ) = 1)
    (φ : X → ℝ) (hφ : Continuous φ) {p : V} (hp : p ∈ U) (v : V) :
    fderiv ℝ (fun z => ∫ y, φ y ∂μ.withDensity (fun y => ENNReal.ofReal (k z y))) p v =
      ∫ y, (φ y - ∫ y, φ y ∂μ.withDensity (fun y => ENNReal.ofReal (k p y))) *
        densityScore k p v y ∂μ.withDensity (fun y => ENNReal.ofReal (k p y)) := by
  let m := ∫ y, φ y ∂μ.withDensity (fun y => ENNReal.ofReal (k p y))
  have hkcont := density_slice_continuous hk hp
  have hDcont := density_derivative_slice_continuous hD hp
  have hDi : Integrable (fun y => φ y • fderiv ℝ (fun z => k z y) p) μ :=
    (hφ.smul hDcont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq : (∫ y, densityScore k p v y * k p y ∂μ) = 0 := by
    have h := integral_densityScore_eq_zero μ hU k hk hD hd hpos hnorm hp v
    rw [integral_withDensity_eq_integral_toReal_smul hkcont.measurable.ennreal_ofReal
      (by simp)] at h
    simpa only [ENNReal.toReal_ofReal (hpos p hp _).le, smul_eq_mul, mul_comm] using h
  have hqcont := densityScore_continuous hk hD hp (hd p hp) (hpos p hp) v
  have hi1 : Integrable (fun y => φ y * densityScore k p v y * k p y) μ :=
    ((hφ.mul hqcont).mul hkcont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun y => m * (densityScore k p v y * k p y)) μ :=
    (continuous_const.mul (hqcont.mul hkcont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [(hasFDerivAt_integral_density μ hU k hk hD hd hpos φ hφ hp).fderiv,
    ContinuousLinearMap.integral_apply hDi v,
    integral_withDensity_eq_integral_toReal_smul hkcont.measurable.ennreal_ofReal (by simp)]
  simp only [smul_apply, smul_eq_mul, ENNReal.toReal_ofReal (hpos p hp _).le]
  change (∫ y, φ y * fderiv ℝ (fun z => k z y) p v ∂μ) =
    ∫ y, k p y * ((φ y - m) * densityScore k p v y) ∂μ
  calc
    _ = ∫ y, φ y * densityScore k p v y * k p y ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [densityScore_eq v y (hd p hp y) (hpos p hp y)]
      field_simp [ne_of_gt (hpos p hp y)]
    _ = (∫ y, φ y * densityScore k p v y * k p y ∂μ) -
        ∫ y, m * (densityScore k p v y * k p y) ∂μ := by
      rw [integral_const_mul, hq, mul_zero, sub_zero]
    _ = _ := by
      rw [← integral_sub hi1 hi2]
      apply integral_congr_ae
      filter_upwards with y
      ring

/-- Choose the actual score using p and v, then freeze it as the input test.
The directional derivative of its actual expectation is its second moment. -/
theorem density_frozen_score_derivative (μ : Measure X) [IsFiniteMeasure μ]
    {U : Set V} (hU : IsOpen U) (k : V → X → ℝ)
    (hk : ContinuousOn (Function.uncurry k) (U ×ˢ univ))
    (hD : ContinuousOn (fun z : V × X => fderiv ℝ (fun p => k p z.2) z.1)
      (U ×ˢ univ))
    (hd : ∀ p ∈ U, ∀ y, DifferentiableAt ℝ (fun z => k z y) p)
    (hpos : ∀ p ∈ U, ∀ y, 0 < k p y)
    (hnorm : ∀ p ∈ U, (∫ y, k p y ∂μ) = 1) {p : V} (hp : p ∈ U) (v : V) :
    fderiv ℝ (fun z => ∫ y, densityScore k p v y
      ∂μ.withDensity (fun y => ENNReal.ofReal (k z y))) p v =
        ∫ y, (densityScore k p v y) ^ 2
          ∂μ.withDensity (fun y => ENNReal.ofReal (k p y)) := by
  have hc := densityScore_continuous hk hD hp (hd p hp) (hpos p hp) v
  have h := density_integral_directional_eq_covariance μ hU k hk hD hd hpos hnorm
    (densityScore k p v) hc hp v
  simpa only [integral_densityScore_eq_zero μ hU k hk hD hd hpos hnorm hp v,
    sub_zero, pow_two] using h

end MeasureTheory

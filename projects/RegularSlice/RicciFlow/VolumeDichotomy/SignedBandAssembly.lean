/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ScalarBase
import RicciFlow.VolumeDichotomy.GaussianShrinkerRemainder
import RicciFlow.VolumeDichotomy.CalibratedWeightAssembly

/-! # From the geometric signed-band inequality to the calibrated weight

The two estimates use the same multiplier, scalar band and Gaussian measure.
The sole estimate for the correction used here is the manuscript's
`eq:signed-band`, before the final integration of the potential error.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The signed-band estimate and §3 give one calibrated weight for all large
temperatures. Its construction uses the same scalar multiplier in both estimates.
Boundedness of the correction supplies its transpose integrability. -/
theorem signedWeightStatement_of_scalar_base_and_signed_band
    (hn : normalizedGradientRicciSoliton g f) (hLW : LiWangMomentStatement g f)
    {m : ℝ} (hm : 0 < m) (hfloor : ∀ x, m ≤ metricScalarAt g x)
    {p : ℝ} {h : ℝ → ℝ} {W : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (base : ScalarBaseEstimate g f p h W)
    {V : M → ℝ} (hV : RiemannianLocallyLipschitz g V)
    {K ρ T₀ B : ℝ} (hK : 0 ≤ K) (hv : ∀ x, 0 ≤ V x ∧ V x ≤ K)
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) (hT₀ : 4 ≤ T₀) (hB : 0 ≤ B)
    (hsigned : ∀ T : ℝ, T₀ ≤ T →
      let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
      let band := {x | metricScalarAt g x ≤ 4}
      let w := gaussianWeight (f : M → ℝ) T
      transposePairing μ (f : M → ℝ) (metricScalarAt g) V T +
        (1 - ρ) * (∫ x in band, scalarWeightDensity g f h T x * w x ∂μ) ≤
        B + B * ∫ x in band, ((1 + f x) ^ (-(1 / 2 : ℝ)) + T⁻¹) * w x ∂μ) :
    SignedWeightStatement g f := by
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let S := metricScalarAt g
  have hS (x : M) : 0 ≤ S x := hm.le.trans (hfloor x)
  obtain ⟨c, C, hw⟩ := base.bounds
  obtain ⟨ξ, _, A, hA, htail⟩ := base.gaussian
  obtain ⟨D, hD, hrem⟩ := gaussian_calibration_remainder_of_liWangMoment hn hLW hm hfloor
    (ε := 1 / 4) (by norm_num) (by norm_num)
  have hone : WeightBounds S (fun _ => (1 : ℝ)) p 1 1 := by
    refine ⟨hw.p_pos, hw.p_lt_one, zero_lt_one, zero_lt_one, fun _ => le_rfl, ?_⟩
    intro x
    linarith [Real.rpow_nonneg (hS x) (1 - p)]
  have hpos : 0 < A + B + 2 * (B * D) := by positivity
  apply signedWeightStatement_of_weighted_stages (W.contMDiff.of_le (by decide)) hV
    hw hS hK hv (ρ := ρ) (T₀ := T₀) (A := A + B + 2 * (B * D)) (η := p / 4)
    (B := scalarWeightDensity g f h)
  refine {
    rho_pos := hρ
    rho_lt_half := hρ'
    threshold := hT₀
    constant_pos := hpos
    eta_pos := by linarith [hw.p_pos]
    eta_lt_one := by linarith [hw.p_lt_one]
    weight_integrable := fun T ht =>
      (calibration_integrability_of_weightBounds hn hLW hm hfloor W.contMDiff.continuous hw
        (T := T) (by linarith)).2.1
    correction_integrable := ?_
    band_integrable := fun T ht => (htail T (hT₀.trans ht)).2.2.1
    tail_error := fun T => A * T ^ (1 - p / 4)
    signed_error := fun T => B + (B * D) * (T ^ (1 / 2 + (1 / 4 : ℝ)) + T ^ (1 / 4 : ℝ))
    tail := ?_
    signed := ?_
    error_bound := fun T ht => calibration_error_envelope (by linarith) hw.p_lt_one
      (by norm_num) hρ.le hA.le hB (mul_nonneg hB hD.le) }
  · intro T ht
    have htr : Integrable (gaussianTranspose (f : M → ℝ) S T) μ := by
      simpa only [one_mul] using (calibration_integrability_of_weightBounds hn hLW hm hfloor
        continuous_const hone (T := T) (by linarith)).2.1
    exact htr.bdd_mul (c := K) hV.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hv x).1] using
        (hv x).2)
  · intro T ht
    obtain ⟨_, _, _, hpair, _, hb⟩ := htail T (hT₀.trans ht)
    exact hpair ▸ hb
  · intro T ht
    obtain ⟨hi, hb⟩ := hrem T (by linarith)
    have hnneg (x : M) : 0 ≤ ((1 + f x) ^ (-(1 / 2 : ℝ)) + T⁻¹) *
        gaussianWeight (f : M → ℝ) T x := by
      have hf := normalizedGradientRicciSoliton_potential_nonneg hn x
      have htpos : 0 < T := by linarith
      exact mul_nonneg (add_nonneg (Real.rpow_nonneg (by linarith) _) (inv_nonneg.mpr htpos.le))
        (Real.exp_pos _).le
    have he := (setIntegral_le_integral (s := {x | S x ≤ 4}) hi
      (Eventually.of_forall hnneg)).trans hb
    simpa only [mul_assoc] using
      (hsigned T ht).trans (add_le_add (le_refl B) (mul_le_mul_of_nonneg_left he hB))

end RicciFlow.VolumeDichotomy

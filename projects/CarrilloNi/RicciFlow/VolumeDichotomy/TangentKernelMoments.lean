/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.KernelReferenceDistance
import RicciFlow.Bamler.MetricFlow.Centers

/-! Actual H-concentration supplies every second-moment integrability input
used in the kernel reference-distance argument. No integrability hypothesis
is imposed separately on the selected centers or kernels. -/
noncomputable section
open Set Filter MeasureTheory Metric Bamler Bamler.MetricFlow
open scoped Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- A genuine finite extended second-moment bound gives the real second
moment and its integrability, without any prior moment assumption. -/
theorem second_moment_integrable_and_le_of_metricVariance_dirac_le
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]
    (z : X) {V : ℝ} (hV : 0 ≤ V)
    (h : metricVariance (Measure.dirac z) μ ≤ ENNReal.ofReal V) :
    Integrable (fun y => (dist z y)^2) μ ∧ (∫ y, (dist z y)^2 ∂μ) ≤ V := by
  have hlin : (∫⁻ y, ENNReal.ofReal ((dist z y)^2) ∂μ) ≤ ENNReal.ofReal V := by
    simpa only [metricVariance_dirac_left, edist_dist,
      ENNReal.ofReal_pow dist_nonneg] using h
  have hi : Integrable (fun y => (dist z y)^2) μ :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _ => sq_nonneg _))).mpr
      (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, (ENNReal.ofReal_le_ofReal_iff hV).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => sq_nonneg _))]
  exact hlin

/-- Actual concentration and actual chart masses give the two-kernel
reference distance. H-centers, integrability and their moment bounds are
constructed internally on the actual earlier slice. -/
theorem kernel_reference_edist_le_of_concentration_and_ball_masses
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (s t : I) (hst : s ≤ t) (p q : F.Slice t) (x y : F.Slice s)
    {rx ry bx byy : ℝ} (hbx : 0 < bx) (hby : 0 < byy)
    (hmx : bx ≤ (F.kernel s t hst p).real (ball x rx))
    (hmy : byy ≤ (F.kernel s t hst q).real (ball y ry)) :
    let V := (H : ℝ) * ((t : ℝ)-s)
    edist x y ≤ ENNReal.ofReal (rx + Real.sqrt (V / bx) + Real.sqrt V) + edist p q +
      ENNReal.ofReal (ry + Real.sqrt (V / byy) + Real.sqrt V) := by
  intro V
  obtain ⟨cx,hcx⟩ := F.exists_isHCenter hF s t hst p
  obtain ⟨cy,hcy⟩ := F.exists_isHCenter hF s t hst q
  have hV : 0 ≤ V := mul_nonneg H.coe_nonneg (sub_nonneg.mpr hst)
  obtain ⟨hix,hVx⟩ := second_moment_integrable_and_le_of_metricVariance_dirac_le _ cx hV hcx
  obtain ⟨hiy,hVy⟩ := second_moment_integrable_and_le_of_metricVariance_dirac_le _ cy hV hcy
  exact kernel_reference_edist_le_of_mass_and_second_moments F s t hst p q x y cx cy
    hbx hby hmx hmy hix hiy hVx hVy

end RicciFlow.VolumeDichotomy

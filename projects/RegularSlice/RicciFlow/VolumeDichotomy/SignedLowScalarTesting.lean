/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ScalarBaseIntegral
import RicciFlow.VolumeDichotomy.SignedGaussianCutoffLimit

/-! # Compact Gaussian testing of the low-scalar density -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The logarithmic slope prescribed on [3,∞) fixes the power tail of every
positive admissible multiplier, including the normalization at its left endpoint. -/
theorem signed_multiplier_power_tail {h : ℝ → ℝ} {p : ℝ} (hh : Differentiable ℝ h)
    (hpos : ∀ s, 0 < h s) (hslope : ∀ s ≥ 3, -s * deriv h s / h s = p) :
    ∀ s ≥ 3, h s = (h 3*(3:ℝ)^p)*s^(-p) := by
  intro s hs
  let H := fun t : ℝ => h t * t^p
  have hder (t : ℝ) (ht : t ∈ uIcc 3 s) : HasDerivAt H 0 t := by
    rw [uIcc_of_le hs] at ht
    have ht₀ : 0 < t := by linarith only [ht.1]
    have he := (div_eq_iff (hpos t).ne').mp (hslope t ht.1)
    have hd := (hh t).hasDerivAt.mul (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht₀.ne'))
    convert hd using 1
    rw [Real.rpow_sub ht₀,Real.rpow_one]
    field_simp [ht₀.ne']
    nlinarith only [congrArg (fun a : ℝ => a*t^p) he]
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H) (f' := fun _ => (0:ℝ))
    hder (by simp)
  rw [intervalIntegral.integral_zero] at hft
  change 0 = h s*s^p-h 3*(3:ℝ)^p at hft
  have hs₀ : 0 < s := by linarith only [hs]
  rw [Real.rpow_neg hs₀.le,← div_eq_mul_inv]
  exact (eq_div_iff (Real.rpow_pos_of_pos hs₀ p).ne').2 (by linarith only [hft])

/-- The compact Gaussian tests recover the full scalar-density integral on S≤4 for
every admissible signed multiplier. Absolute integrability is derived on the band. -/
theorem original_signed_scalar_band_test_limit_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0) (hLW : LiWangMomentStatement g f)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    {p : ℝ} (hp : 0 ≤ p) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hpos : ∀ s, 0 < h s)
    (hslope : ∀ s ≥ 3, -s * deriv h s / h s = p) {T : ℝ} (hT : 4 ≤ T) :
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    let band := {x | metricScalarAt g x ≤ 4}
    let G := gaussianWeight (f : M → ℝ) T
    let B := scalarWeightDensity g f h T
    let ψ := fun l : ℕ => gaussianRadialSmoothTest f gaussianExhaustionCutoff
      gaussianExhaustionCutoff.contDiff T (l+1 : ℕ)
    IntegrableOn (fun x => B x*G x) band μ ∧
      Tendsto (fun l => ∫ x in band, B x*ψ l x ∂μ) atTop (𝓝 (∫ x in band, B x*G x ∂μ)) := by
  intro μ band G B ψ
  obtain ⟨m,hm,hfloor⟩ := scalar_lower_bound_of_zero_avr_at_center hn hdim hzero κ
    hcompare hreg hexclude
  have ht := signed_multiplier_power_tail (hh.differentiable (by simp)) hpos hslope
  obtain ⟨J,_,hj⟩ := bounded_scalar_multiplier_jets hh hp ht
  obtain ⟨_,_,hquot⟩ := scalar_quotients_on_tail_support_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hm hfloor
  obtain ⟨C,hC,hpoly⟩ := scalarWeightDensity_polynomial_bound hn hj
    (fun x => hm.trans_le (hfloor x)) hquot
  have hmom := integrable_potential_pow_gaussian_of_liWangMoment hn hLW hm hfloor 4
    (show 1 ≤ T by linarith only [hT])
  have hband : MeasurableSet band :=
    measurableSet_le (metricScalar_smooth g).continuous.measurable measurable_const
  have hG : Continuous G := Real.continuous_exp.comp (f.contMDiff.continuous.neg.div_const T)
  have hint : IntegrableOn (fun x => B x*G x) band μ := by
    apply (hmom.const_mul C).integrableOn.mono'
    · exact ((continuous_scalarWeightDensity hn hh T).mul hG).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hband] with x hx
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < G x from Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_right (hpoly x (Or.inr hx) T hT) (Real.exp_pos _).le).trans_eq
        (by change _ * G x = C * ((1 + f x)^4 * G x); ring)
  refine ⟨hint,?_⟩
  obtain ⟨K,_,hb,_,_⟩ := gaussianExhaustionCutoff_bounds
  have hlim := (integral_radial_profile_tendsto (μ.restrict band) (f : M → ℝ) _
    f.contMDiff.continuous.measurable hint gaussianExhaustionCutoff
    (show ContDiff ℝ ∞ (gaussianExhaustionCutoff : ℝ → ℝ) from
      gaussianExhaustionCutoff.contDiff).continuous hb 0).2
  simp only [pow_zero,div_one,gaussianExhaustionCutoff_zero,one_mul] at hlim
  convert hlim using 1
  funext n
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change B x*(gaussianExhaustionCutoff (f x/(n+1 : ℕ))*G x) = _
    ring

end RicciFlow.VolumeDichotomy

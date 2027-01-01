/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedLowScalarTesting
import RicciFlow.VolumeDichotomy.SignedGaussianCutoffLimit

/-! # Uniform compact-core error for the low-scalar density -/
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

/-- Cutting the original scalar-density term by the same inner potential cutoff as
the signed correction costs a single constant before the temperature and outer
radius. The estimate applies on the entire low-scalar band, including its core. -/
theorem original_signed_scalar_core_cost_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    {p : ℝ} (hp : 0 ≤ p) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hpos : ∀ s, 0 < h s)
    (hslope : ∀ s ≥ 3, -s * deriv h s / h s = p) (F : ℝ) :
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    let band := {x | metricScalarAt g x ≤ 4}
    let χ := fun x => Real.smoothTransition (f x-F)
    ∃ L : ℝ, 0 ≤ L ∧ ∀ T ≥ (4:ℝ), ∀ l : ℕ,
      let ψ := gaussianRadialSmoothTest f gaussianExhaustionCutoff
        gaussianExhaustionCutoff.contDiff T (l+1 : ℕ)
      |∫ x in band, (1-χ x)*scalarWeightDensity g f h T x*ψ x ∂μ| ≤ L := by
  intro μ band χ
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  have : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  obtain ⟨m,hm,hfloor⟩ := scalar_lower_bound_of_zero_avr_at_center hn hdim hzero κ
    hcompare hreg hexclude
  have ht := signed_multiplier_power_tail (hh.differentiable (by simp)) hpos hslope
  obtain ⟨J,_,hj⟩ := bounded_scalar_multiplier_jets hh hp ht
  obtain ⟨_,_,hquot⟩ := scalar_quotients_on_tail_support_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hm hfloor
  obtain ⟨C,hC,hpoly⟩ := scalarWeightDensity_polynomial_bound hn hj
    (fun x => hm.trans_le (hfloor x)) hquot
  let K := (f : M → ℝ) ⁻¹' Icc 0 (F+1)
  have hK : IsCompact K :=
    (normalizedGradientRicciSoliton_potential_isProperMap hn).isCompact_preimage isCompact_Icc
  let D := C*(2+|F|)^4
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨D*(μ.restrict band).real K,mul_nonneg hD ENNReal.toReal_nonneg,?_⟩
  intro T hT l ψ
  let U := fun x => (1-χ x)*scalarWeightDensity g f h T x*ψ x
  have hb : MeasurableSet band :=
    measurableSet_le (metricScalar_smooth g).continuous.measurable measurable_const
  have hzero (x : M) (hx : x ∉ K) : U x = 0 := by
    have hf := normalizedGradientRicciSoliton_potential_nonneg hn x
    have hfx : F+1 < f x := lt_of_not_ge (fun h => hx ⟨hf,h⟩)
    simp only [U,χ,Real.smoothTransition.one_of_one_le
      (show 1 ≤ f x-F by linarith only [hfx]),sub_self,zero_mul]
  have hμK : (μ.restrict band) K < ⊤ :=
    lt_of_le_of_lt (Measure.restrict_le_self (s := band) (μ := μ) K) hK.measure_lt_top
  change |∫ x, U x ∂(μ.restrict band)| ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) hzero]
  rw [← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const_ae' hμK
  filter_upwards [ae_restrict_mem hb] with x hs
  intro hx
  have hf := normalizedGradientRicciSoliton_potential_nonneg hn x
  have hp' : f x ≤ F+1 := hx.2
  have hP : |scalarWeightDensity g f h T x| ≤ D := (hpoly x (Or.inr hs) T hT).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hf])
      (by linarith only [hp',le_abs_self F]) 4) hC.le)
  have hψ₀ : 0 ≤ ψ x := mul_nonneg gaussianExhaustionCutoff.nonneg (Real.exp_pos _).le
  have hψ₁ : ψ x ≤ 1 := (mul_le_of_le_one_right gaussianExhaustionCutoff.nonneg
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hf)
      (by linarith only [hT])))).trans gaussianExhaustionCutoff.le_one
  change ‖(1-χ x)*scalarWeightDensity g f h T x*ψ x‖ ≤ D
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hψ₀,
    abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
  exact (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))
    (abs_nonneg _)) hψ₁).trans ((mul_le_of_le_one_left (abs_nonneg _)
    (sub_le_self _ (Real.smoothTransition.nonneg _))).trans hP)

end RicciFlow.VolumeDichotomy

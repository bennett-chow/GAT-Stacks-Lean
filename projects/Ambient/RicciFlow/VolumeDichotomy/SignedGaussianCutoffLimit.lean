/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedCorrectionMeasure
import RicciFlow.VolumeDichotomy.ScalarTailMoments
import RicciFlow.VolumeDichotomy.GaussianExhaustion

/-! # Removing the outer potential cutoff before the spectral regularizer -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [ConnectedSpace M] in
/-- A bounded measurable correction has the exact three moments used by Gaussian
exhaustion. The shrinker identity gives S≤f and the single-slice estimate supplies
one polynomial moment. Spatial derivatives of the weight are unnecessary here. -/
theorem signed_weight_gaussian_moments
    (hn : normalizedGradientRicciSoliton g f) (hLW : LiWangMomentStatement g f)
    {m : ℝ} (hm : 0 < m) (hS : ∀ x, m ≤ metricScalarAt g x) {T : ℝ} (hT : 1 ≤ T)
    {V : M → ℝ} (hV : Measurable V) {C : ℝ} (hC : ∀ x, |V x| ≤ C) :
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    let G := gaussianWeight (f : M → ℝ) T
    Integrable (fun x => V x*G x) μ ∧ Integrable (fun x => f x*V x*G x) μ ∧
      Integrable (fun x => metricScalarAt g x*V x*G x) μ := by
  intro μ G
  have hf := normalizedGradientRicciSoliton_potential_nonneg hn
  have hSc := normalizedGradientRicciSoliton_scalar_nonneg hn
  have hfm := f.contMDiff.continuous.measurable
  have hSm := (metricScalar_smooth g).continuous.measurable
  have hw : Measurable G := (hfm.neg.div_const T).exp
  have hi := integrable_potential_pow_gaussian_of_liWangMoment hn hLW hm hS 1 hT
  apply gaussian_weighted_moments_of_norm_moment μ _ _ V T hfm hSm hV hf hSc
  apply (hi.const_mul (2*C)).mono' (((measurable_const.add hfm).add hSm).mul hV.abs |>.mul
    hw).aestronglyMeasurable
  filter_upwards with x
  have hpos : 0 ≤ 1+f x+metricScalarAt g x := by linarith only [hf x,hSc x]
  have hgauss : 0 ≤ G x := (Real.exp_pos _).le
  have hc0 : 0 ≤ C := (abs_nonneg _).trans (hC x)
  have hcoeff : 1+f x+metricScalarAt g x ≤ 2*(1+f x) := by
    linarith only [hn.2.2 x,normGradSqFun_nonneg g f x]
  change ‖(1+f x+metricScalarAt g x) * |V x| * G x‖ ≤ 2*C*((1+f x)^1*G x)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg hpos (abs_nonneg _)) hgauss),pow_one]
  have hb := mul_le_mul hcoeff (hC x) (abs_nonneg _)
    (show 0 ≤ 2*(1+f x) by linarith only [hf x])
  nlinarith only [mul_le_mul_of_nonneg_right hb hgauss]

/-- If the actual positive-regularization weights satisfy a uniform estimate on
compact Gaussian radial tests, first remove the outer cutoff at each ε>0 and then
send ε to zero. An arbitrary fixed finite coefficient of ε is allowed at fixed T. -/
theorem signedGlobalCorrection_pairing_le_of_compact_estimates
    (hn : normalizedGradientRicciSoliton g f) (hLW : LiWangMomentStatement g f)
    (hdim : Module.finrank ℝ E = 4) {m : ℝ} (hm : 0 < m) (hS : ∀ x, m ≤ metricScalarAt g x)
    {h J : ℝ → ℝ} (hh : Continuous h) (hJ : Continuous J) (P A α ρ F : ℝ)
    {δ : ℝ} (hδ : 0 < δ) {T : ℝ} (hT : 1 ≤ T) (B D R : ℝ) :
    let V := signedGlobalCorrection g f h J P A α ρ δ F
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    let ψ := fun l : ℕ => gaussianRadialSmoothTest f gaussianExhaustionCutoff
      gaussianExhaustionCutoff.contDiff T (l+1 : ℕ)
    (∀ ε ∈ Ioc 0 δ, ∀ x, |V ε x| ≤ B) →
    (∀ ε ∈ Ioc 0 δ, ∀ᶠ l : ℕ in atTop,
      (∫ x, V ε x * calibrationAdjoint g f (ψ l) x ∂μ) ≤ D + R*ε) →
      transposePairing μ (f : M → ℝ) (metricScalarAt g) (V 0) T ≤ D := by
  intro V μ ψ hbound hloc
  let ε := fun n : ℕ => δ / ((n:ℝ)+1)
  have hε (n : ℕ) : ε n ∈ Ioc 0 δ := by
    refine ⟨div_pos hδ (by positivity),?_⟩
    exact div_le_self hδ.le (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  have hzero : Tendsto ε atTop (𝓝 0) := by
    have hc := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1:ℝ)))
    simpa only [ε,div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_const_nhds (x := δ)).mul (tendsto_inv_atTop_zero.comp hc)
  have hi (n : ℕ) := signed_weight_gaussian_moments hn hLW hm hS hT
    (signedGlobalCorrection_measurable g f hdim hh hJ P A α ρ δ F (ε n)) (hbound _ (hε n))
  have hupper (n : ℕ) :
      transposePairing μ (f : M → ℝ) (metricScalarAt g) (V (ε n)) T ≤ D+R*ε n := by
    have hx := gaussianAdjoint_exhaustion hn hdim (V (ε n)) T (hi n).1 (hi n).2.1 (hi n).2.2
    exact le_of_tendsto hx.2.2 (hloc (ε n) (hε n))
  have hconv := signed_transposePairing_tendsto_of_bounded_weights hn hLW hm hS hT
    (fun n => V (ε n)) (V 0) (fun n => (signedGlobalCorrection_measurable g f hdim hh hJ
      P A α ρ δ F (ε n)).aestronglyMeasurable) (fun n => hbound _ (hε n))
    (fun x => (signedGlobalCorrection_continuous_in_epsilon g f h hJ P A α ρ δ F x
      ).continuousAt.tendsto.comp hzero)
  have hlim := (tendsto_const_nhds (x := D)).add ((tendsto_const_nhds (x := R)).mul hzero)
  simpa only [mul_zero,add_zero] using le_of_tendsto_of_tendsto' hconv hlim hupper

end RicciFlow.VolumeDichotomy

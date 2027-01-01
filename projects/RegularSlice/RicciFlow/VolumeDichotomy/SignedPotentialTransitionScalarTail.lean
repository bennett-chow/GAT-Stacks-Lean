/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedPotentialTransitionScalar
import RicciFlow.VolumeDichotomy.ScalarTailBoundaryFlux
import RicciFlow.VolumeDichotomy.ScalarTailMoments
import RicciFlow.VolumeDichotomy.SignedOuterScalarCost

/-! # The scalar-switch outer flux vanishes by the actual Gaussian moment

The varying weight is only bounded in value. No derivative of that weight
appears in the contraction bound or in the exhaustion argument.
-/
noncomputable section
open Bundle Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Physical scalar gradients are uniformly bounded on the whole S≤4 band,
using the genuine scalar quotient estimate rather than a scalar-jet hypothesis. -/
theorem original_signed_scalar_gradient_bound [ConnectedSpace M]
    [T2Space (TangentBundle 𝓘(ℝ, E) M)]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ G : ℝ, 0 < G ∧ ∀ x, metricScalarAt g x ≤ 4 →
      normGradSqFun g (metricScalarAt g) x ≤ G := by
  obtain ⟨m,hm,hfloor⟩ := scalar_lower_bound_of_zero_avr_at_center hn hdim hzero κ
    hcompare hreg hexclude
  obtain ⟨A,hA,hbound⟩ := scalar_quotients_on_tail_support_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hm hfloor
  refine ⟨64 * A,by positivity,?_⟩
  intro x hx
  have hS : 0 < metricScalarAt g x := hm.trans_le (hfloor x)
  have hz := (hbound x (Or.inr hx)).2.1
  change |normGradSqFun g (metricScalarAt g) x / (metricScalarAt g x)^3| ≤ A at hz
  have hg := (div_le_iff₀ (pow_pos hS 3)).mp ((le_abs_self _).trans hz)
  have hp : (metricScalarAt g x)^3 ≤ 64 := by
    have := pow_le_pow_left₀ hS.le hx 3
    norm_num at this
    exact this
  exact hg.trans (by nlinarith [mul_le_mul_of_nonneg_left hp hA.le])

/-- Exhaustion removes the actual scalar-switch boundary term. The single
first Gaussian moment is supplied by the existing original shrinker theorem. -/
theorem scalar_switch_outer_flux_tendsto_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f W : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hn : normalizedGradientRicciSoliton g f) (hLW : LiWangMomentStatement g f)
    {m : ℝ} (hm : 0 < m) (hfloor : ∀ x, m ≤ metricScalarAt g x)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    {B H G : ℝ} (hB : 0 ≤ B) (hH : 0 ≤ H) (hG : 0 ≤ G)
    (hW : ∀ x, metricScalarAt g x ≤ 4 → |W x| ≤ B)
    (hderiv : ∀ s, m ≤ s → s ≤ 4 → |deriv h s| ≤ H)
    (hzero : ∀ s, 4 < s → deriv h s = 0)
    (hgrad : ∀ x, metricScalarAt g x ≤ 4 → normGradSqFun g (metricScalarAt g) x ≤ G)
    {T : ℝ} (hT : 1 ≤ T) :
    let S : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨metricScalarAt g,metricScalar_smooth g⟩
    let b := fun x => W x * deriv h (metricScalarAt g x)
    (∀ l, Integrable (fun x => scalarTailExteriorFlux g f S b l x *
      gaussianWeight (f : M → ℝ) T x) (riemannianVolumeMeasure 𝓘(ℝ, E) M g)) ∧
    Tendsto (fun l => ∫ x, scalarTailExteriorFlux g f S b l x *
      gaussianWeight (f : M → ℝ) T x ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g))
      atTop (𝓝 0) := by
  intro S b
  have hf := normalizedGradientRicciSoliton_potential_nonneg hn
  have hgradf (x : M) : normGradSqFun g f x ≤ f x := by
    have he := hn.2.2 x
    change metricScalarAt g x + normGradSqFun g f x = f x at he
    linarith [normalizedGradientRicciSoliton_scalar_nonneg hn x]
  let P := fun x => g.inner x (gradientFun g f x) (gradientFun g S x)
  have hpair (x : M) (hx : metricScalarAt g x ≤ 4) : |P x| ≤ (G + 1) * (1 + f x) := by
    have hc := g.metric_inner_cauchy_schwarz_sq x (gradientFun g f x) (gradientFun g S x)
    change (P x)^2 ≤ normGradSqFun g f x * normGradSqFun g (metricScalarAt g) x at hc
    have hb := mul_le_mul (hgradf x) (hgrad x hx)
      (normGradSqFun_nonneg g _ x) (hf x)
    have hh' : (P x)^2 ≤ f x * G := hc.trans hb
    have hs : 2 * |P x| ≤ (P x)^2 + 1 := by
      nlinarith [sq_nonneg (|P x| - 1),sq_abs (P x)]
    have hfx := hf x
    nlinarith [mul_nonneg hG (hf x)]
  have hcoef (x : M) : |b x * P x| ≤ (B * H * (G + 1)) * (1 + f x)^1 := by
    by_cases hx : metricScalarAt g x ≤ 4
    · rw [abs_mul]
      have hb : |b x| ≤ B * H := by
        change |W x * deriv h (metricScalarAt g x)| ≤ B * H
        rw [abs_mul]
        exact mul_le_mul (hW x hx) (hderiv _ (hfloor x) hx) (abs_nonneg _) hB
      simpa only [pow_one,mul_assoc] using
        mul_le_mul hb (hpair x hx) (abs_nonneg _) (mul_nonneg hB hH)
    · have hz : b x = 0 := by dsimp [b]; rw [hzero _ (lt_of_not_ge hx),mul_zero]
      rw [hz,zero_mul,abs_zero]
      have hfx := hf x
      positivity
  have hc : Continuous P := by
    change Continuous (fun x => g.inner x (gradG g f x) (gradG g S x))
    exact (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g
      (gradG g f) (gradG g S)).continuous
  have hbcont : Continuous b := W.contMDiff.continuous.mul
    (((contDiff_infty_iff_deriv.mp hh).2.continuous).comp (metricScalar_smooth g).continuous)
  exact scalarTailExteriorFlux_tendsto_zero_of_polynomial_bound g f S b T 1
    (by positivity : 0 ≤ B * H * (G + 1)) (hbcont.mul hc).aestronglyMeasurable hcoef
    (integrable_potential_pow_gaussian_of_liWangMoment hn hLW hm hfloor 1 hT)

end RicciFlow.VolumeDichotomy

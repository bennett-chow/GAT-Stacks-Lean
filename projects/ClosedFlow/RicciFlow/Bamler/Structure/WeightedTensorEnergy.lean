/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ImprovedL2Integral
import RicciFlow.Bamler.Entropy.PointedSolitonEnergy
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.SolitonDefectBounds

/-! # A uniform doubled-weight tensor soliton energy bound -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- The improved time-energy constant also controls the actual soliton
tensor, with a dimensional factor. -/
def weightedSolitonTimeConstant (n : ℕ) (Y : ℝ) : ℝ :=
  ((n : ℝ) + 4) * improvedL2TimeConstant n Y

theorem weightedSolitonTimeConstant_nonneg (n : ℕ) (Y : ℝ) :
    0 ≤ weightedSolitonTimeConstant n Y := by
  unfold weightedSolitonTimeConstant improvedL2TimeConstant weightedCurvatureTimeConstant
    weightedEnergySourceConstant weightedEnergyBoundaryConstant
  positivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual doubled-weight soliton energy is integrable and uniformly
bounded on the enlarged improved-L2 band, from the single outer Nash bound. -/
theorem weighted_soliton_energy_integrable_and_le_log
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T r θ α Y : ℝ} (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ha : a ≤ T - 2 * r ^ 2) (hr : 0 < r) (hTb : T ≤ b)
    (hθ : θ ∈ Ioc (0 : ℝ) (1 / 2)) (p : M)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * r ^ 2) T p) :
    let F := fun t => ∫ x, (T - t) * kernelSolitonDefectSq S.base.metric K t T p x *
      Real.exp (2 * α * kernelPotential S.base.metric K t T p x)
        ∂conjugateKernelMeasure S.base.metric K T p t
    IntervalIntegrable F volume (T - (11 / 10) * r ^ 2) (T - θ * r ^ 2) ∧
      (∫ t in (T - (11 / 10) * r ^ 2)..(T - θ * r ^ 2), F t) ≤
        weightedSolitonTimeConstant (Module.finrank ℝ E) Y * |Real.log θ| := by
  let n : ℝ := Module.finrank ℝ E
  let s := T - (11 / 10 : ℝ) * r ^ 2
  let d := T - θ * r ^ 2
  let τ := fun t => T - t
  let f := fun t => kernelPotential S.base.metric K t T p
  let q := fun t => normGradSqFun (S.base.metric t) (f t)
  let Hsq := fun t x => normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (f t) x)
  let Asq := fun t x => normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
  let e := fun t x => Real.exp (2 * α * f t x)
  let ν := fun t => conjugateKernelMeasure S.base.metric K T p t
  let D := fun t x => τ t * kernelSolitonDefectSq S.base.metric K t T p x * e t x
  let F := fun t => ∫ x, D t x ∂ν t
  let A := fun t x => (τ t * Asq t x + τ t * Hsq t x + q t x + τ t * (q t x) ^ 2 +
    (1 / τ t) * Real.exp (α * f t x) + 1 / τ t) * e t x
  let G := fun t => ∫ x, A t x ∂ν t
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have has : a < s := by dsimp only [s]; linarith only [ha, hr2]
  have hdT : d < T := by dsimp only [d]; linarith only [mul_pos hθ.1 hr2]
  have hsd : s < d := by
    have hh := mul_le_mul_of_nonneg_right hθ.2 hr2.le
    dsimp only [s, d]
    linarith only [hh, hr2]
  have htime (t : ℝ) (ht : t ∈ Icc s d) : t ∈ Ioo a T :=
    ⟨has.trans_le ht.1, ht.2.trans_lt hdT⟩
  have hB : Icc s d ⊆ J.carrier := fun t ht =>
    hcarrier ⟨(htime t ht).1.le, (htime t ht).2.le⟩
  have hDc : ContinuousOn (Function.uncurry D) (Icc s d ×ˢ univ) :=
    exp_kernelPotential_soliton_energy_continuousOn S hS hK hg has.le hsd hdT hTb hB p (2 * α)
  have hFc : ContinuousOn F (Icc s d) :=
    integral_exp_kernelPotential_soliton_energy_continuousOn S hS hK hg has.le hsd hdT hTb
      hB p (2 * α)
  have hFi : IntervalIntegrable F volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd.le] using hFc)
  obtain ⟨hGi, hGbound⟩ := improved_weighted_energy_integrable_and_le_log S hS hflow hcarrier
    hg hK ha hr hTb hθ p hα hN
  have hdom (t : ℝ) (ht : t ∈ Icc s d) : F t ≤ (n + 4) * G t := by
    have hτ : 0 < τ t := sub_pos.mpr (htime t ht).2
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime t ht).1.le (htime t ht).2.le hTb p
    have hf := kernelPotential_contMDiff hK (htime t ht).1.le (htime t ht).2 hTb p
    have hH : Continuous (Hsq t) :=
      (normSq_hessTensorAt_contMDiff (S.base.metric t) hf).continuous
    have hA : Continuous (Asq t) := by
      simpa only [Asq, metricRicci_apply] using
        (Tensor.RSTensor.normSq0S_smooth (S.base.metric t)
          (metricRicci (S.base.metric t))).continuous
    have hq : Continuous (q t) := (normGradSqFun_contMDiff (S.base.metric t) hf).continuous
    have he (β : ℝ) : Continuous (fun x => Real.exp (β * f t x)) :=
      Real.continuous_exp.comp (continuous_const.mul hf.continuous)
    have hi {v : M → ℝ} (hc : Continuous v) : Integrable v (ν t) :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hAi : Integrable (A t) (ν t) :=
      hi ((((((continuous_const.mul hA).add (continuous_const.mul hH)).add hq).add
        (continuous_const.mul (hq.pow 2))).add (continuous_const.mul (he α))).add
          continuous_const |>.mul (he (2 * α)))
    have hDi : Integrable (D t) (ν t) :=
      hi (continuousOn_univ.mp (ContinuousOn.uncurry_left t ht hDc))
    calc
      F t ≤ ∫ x, (n + 4) * A t x ∂ν t := by
        apply integral_mono hDi (hAi.const_mul (n + 4))
        intro x
        have hbase := ricciHessian_soliton_energy_le (S.base.metric t) (f t) hτ x
        have hH0 : 0 ≤ τ t * Hsq t x := mul_nonneg hτ.le (normSq0S_nonneg _ _ _ _)
        have hA0 : 0 ≤ τ t * Asq t x := mul_nonneg hτ.le (normSq0S_nonneg _ _ _ _)
        have hq0 : 0 ≤ q t x := metric_inner_self_nonneg (S.base.metric t) x
          (gradientFun (S.base.metric t) (f t) x)
        have hq20 : 0 ≤ τ t * (q t x) ^ 2 := mul_nonneg hτ.le (sq_nonneg _)
        have he0 : 0 ≤ (1 / τ t) * Real.exp (α * f t x) := by positivity
        have hi0 : 0 ≤ 1 / τ t := by positivity
        have hscalar : τ t * kernelSolitonDefectSq S.base.metric K t T p x ≤
            (n + 4) * (τ t * Asq t x + τ t * Hsq t x + q t x + τ t * (q t x) ^ 2 +
              (1 / τ t) * Real.exp (α * f t x) + 1 / τ t) := by
          change τ t * kernelSolitonDefectSq S.base.metric K t T p x ≤
            4 * τ t * (Hsq t x + Asq t x) + n / τ t at hbase
          have hrest := mul_nonneg (show 0 ≤ n + 4 by positivity)
            (add_nonneg (add_nonneg hq0 hq20) he0)
          have hcurv := mul_nonneg hn (add_nonneg hA0 hH0)
          simp only [div_eq_mul_inv, one_mul] at hbase hrest hcurv hi0 ⊢
          nlinarith only [hbase, hrest, hcurv, hi0]
        have hh := mul_le_mul_of_nonneg_right hscalar (Real.exp_pos (2 * α * f t x)).le
        change τ t * kernelSolitonDefectSq S.base.metric K t T p x * e t x ≤
          (n + 4) * A t x
        dsimp only [A, e]
        nlinarith only [hh]
      _ = (n + 4) * G t := integral_const_mul _ _
  have hbound := intervalIntegral.integral_mono_on (μ := volume) hsd.le hFi
    (hGi.const_mul (n + 4)) hdom
  rw [intervalIntegral.integral_const_mul] at hbound
  refine ⟨hFi, hbound.trans ?_⟩
  have hh := mul_le_mul_of_nonneg_left hGbound (show 0 ≤ n + 4 by positivity)
  simpa only [weightedSolitonTimeConstant, n, mul_assoc] using hh

end RicciFlow.Bamler.Structure

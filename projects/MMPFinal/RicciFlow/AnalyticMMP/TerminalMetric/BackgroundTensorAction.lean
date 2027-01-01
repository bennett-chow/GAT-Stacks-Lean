/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.BackgroundCorrectionEnergy
import RicciFlow.Geometry.Measure.PositiveTensorTransfer
import RicciFlow.Geometry.Measure.BochnerRicciEstimate

/-!
# Actual background terminal action for the density floor

The constant profile and a divergence-free transverse field produce an
explicit terminal-action bound from actual source energies. There is no
coordinate moment or potential-value bound, and no uniform positive-trace
bound is needed. Singular KRF producers remain external to this theorem.
-/

noncomputable section
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace AnalyticMMP.TerminalMetric
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M) {m : M → ℝ}
local notation "ν" => Measure.withDensity (riemannianVolumeMeasure I M g)
  (fun x => ENNReal.ofReal (m x))
/-- Actual background action is controlled by Hessian, density and acceleration energies. -/
theorem integral_background_positive_tensor_le
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hmpos : ∀ x, 0 < m x)
    [IsProbabilityMeasure ν]
    (X φ : C^∞⟮I, M; ℝ⟯)
    (K : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {A : ℝ}
    (hX : ∀ x, g.inner x (gradientFun g X x) (gradientFun g X x) ≤ A ^ 2)
    (hK : ∀ x, g.inner x (K x) (K x) ≤ A ^ 2)
    (hKd : ∀ x, divergence (LeviCivita g) K x = 0)
    (χ : ℕ → C^∞⟮I, M; ℝ⟯)
    (hχc : ∀ j, HasCompactSupport (χ j : M → ℝ))
    (hχ0 : ∀ j x, 0 ≤ χ j x) (hχ1 : ∀ j x, χ j x ≤ 1)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun j => χ j x) atTop (𝓝 1))
    (he : ∀ j, Integrable
      (fun x => g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x)) ν)
    (he0 : Tendsto (fun j => ∫ x,
      g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x) ∂ν) atTop (𝓝 0))
    (S : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (hS : ∀ x, (S x).IsPosSemidef)
    (hSB : AEStronglyMeasurable (fun x => S x (gradG g X x) (gradG g X x)) ν)
    (hidentity : ∀ x, S x (gradG g X x) (gradG g X x) =
      g.inner x (gradG g X x) (gradG g X x) -
        2 * metricRicciAt g x (fun _ : Fin 2 => gradG g X x) -
        (hessFun g φ x (gradG g X x) (gradG g X x) + hessFun g φ x (K x) (K x)) / 2)
    (htr : Integrable (fun x => LinearMap.trace ℝ (TangentSpace I x)
      ((tangentMetricData g x).metric.sharp.toLinearMap.comp (S x))) ν)
    (hRic : Integrable (fun x => metricRicciAt g x (fun _ : Fin 2 => gradG g X x)) ν)
    (hH : Integrable (fun x => normSq0S g x 2
      (hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x)) ν)
    (hmE : Integrable (fun x => g.inner x (gradientFun g m x) (gradientFun g m x) /
      (m x) ^ 2) ν)
    (hφ : Integrable (fun x => g.inner x (gradientFun g φ x) (gradientFun g φ x)) ν)
    (hcB : Integrable (fun x =>
      g.inner x ((LeviCivita g).toFun (gradG g X) x (gradG g X x))
        ((LeviCivita g).toFun (gradG g X) x (gradG g X x))) ν)
    (hcK : Integrable (fun x => g.inner x ((LeviCivita g).toFun K x (K x))
      ((LeviCivita g).toFun K x (K x))) ν) :
    let B := gradG g X
    let EH := ∫ x, normSq0S g x 2
      (hessianSec (metricCov g) (metricCov_smooth g) X X.contMDiff x) ∂ν
    let Im := ∫ x, g.inner x (gradientFun g m x) (gradientFun g m x) / (m x) ^ 2 ∂ν
    let Ep := ∫ x, g.inner x (gradientFun g φ x) (gradientFun g φ x) ∂ν
    let Ec := (∫ x, g.inner x ((LeviCivita g).toFun B x (B x))
      ((LeviCivita g).toFun B x (B x)) ∂ν) +
      (∫ x, g.inner x ((LeviCivita g).toFun K x (K x))
        ((LeviCivita g).toFun K x (K x)) ∂ν)
    let d := (Module.finrank ℝ E : ℝ)
    Integrable (fun x => S x (B x) (B x)) ν ∧
      (∫ x, S x (B x) (B x) ∂ν) ≤
        A ^ 2 + 2 * ((1 + d) * EH +
          Real.sqrt Im * Real.sqrt (2 * A ^ 2 * (1 + d) * EH)) +
        Real.sqrt Ep * Real.sqrt (4 * A ^ 2 * d * EH + 6 * A ^ 4 * Im + Ec) := by
  let w : C^∞⟮I, M; ℝ⟯ := ⟨fun _ => (1 : ℝ), contMDiff_const⟩
  have hw (x : M) : w x = 1 := rfl
  have hwB (x : M) : |w x| ≤ (1 : ℝ) := by simp only [hw, abs_one, le_refl]
  have hdw (x : M) (v : TangentSpace I x) : mvfderiv I w x v = 0 := by
    simp [w, mvfderiv_const]
  have hgw (x : M) : gradientFun g w x = 0 := by
    simp only [w, ContMDiffMap.coeFn_mk, gradientFun_const]
  have hwE : Integrable (fun x => g.inner x (gradientFun g w x) (gradientFun g w x)) ν := by
    simp only [hgw, map_zero]
    exact integrable_const (0 : ℝ)
  have hg (x : M) : gradG g X x = gradientFun g X x := by
    rw [grad_g_apply]
    rfl
  have hB (x : M) : g.inner x (gradG g X x) (gradG g X x) ≤ A ^ 2 := by
    simpa only [hg] using hX x
  have hbe : Integrable (fun x => g.inner x (gradG g X x) (gradG g X x)) ν := by
    apply (integrable_const (A ^ 2)).mono'
      (contMDiff_metric_inner g (gradG g X) (gradG g X)).continuous.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs,
        abs_of_nonneg (metric_inner_self_nonneg g x (gradG g X x))] using hB x
  have hbint : (∫ x, g.inner x (gradG g X x) (gradG g X x) ∂ν) ≤ A ^ 2 := by
    simpa using integral_mono hbe (integrable_const (μ := ν) (A ^ 2)) hB
  have hQ := integrable_backgroundCorrection_energy g ν hm (fun x => ne_of_gt (hmpos x))
    X K hX hK hKd hH hmE hcB hcK
  have hC := integrable_pairedHessian_of_positive_trace g ν w φ (gradG g X) K S
    hS hSB hwB hB hidentity htr hbe hRic
  have hp := integrable_pairedHessianCorrection_of_energy g hm (fun x => ne_of_gt (hmpos x))
    w φ (gradG g X) K ν hφ hC
    (by simpa only [hdw, hw, zero_add, one_mul, one_smul] using hQ.1)
  have hid := integral_positive_tensor_eq_metric_sub_ricci_add_firstOrder g hm hmpos
    w φ (gradG g X) K hwB hB hK S hS hidentity χ hχc hχ0 hχ1
    hlim he he0 hSB htr hbe hRic hφ
    (by simpa only [hdw, hw, zero_add, one_mul, one_smul] using hQ.1)
  have hterm := (integrable_weighted_positive_bilinear_of_trace g ν S hS
    (gradG g X) w hSB w.contMDiff.continuous.measurable.aestronglyMeasurable hwB hB htr).1
  have hR : Integrable (fun x => metricRicciAt g x (fun _ : Fin 2 => gradientFun g X x)) ν := by
    simpa only [← hg] using hRic
  have hr := (abs_integral_gradientRicci_le_of_capacity_energy g hm hmpos w X
    (by norm_num : (0 : ℝ) ≤ 1) hwB hX χ hχc hχ0 hχ1 hlim he he0 hH hR hwE hmE).2
  simp only [hw, one_mul] at hterm hid
  simp only [hw, one_mul, hgw, map_zero, integral_zero, Real.sqrt_zero, mul_zero,
    zero_mul, add_zero, one_pow, mul_one, ← hg] at hr
  have hpbound := hp.2.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by
      simpa only [hdw, hw, zero_add, one_mul, one_smul] using hQ.2))
    (Real.sqrt_nonneg (∫ x, g.inner x (gradientFun g φ x) (gradientFun g φ x) ∂ν)))
  refine ⟨hterm, ?_⟩
  rw [hid]
  have hpair := (le_abs_self _).trans
    (abs_integral_le_integral_abs.trans hpbound)
  have hriclo := (neg_le_abs _).trans hr
  simp only [hw, hdw, zero_add, one_mul, one_smul] at hpair ⊢
  linarith only [hbint, hriclo, hpair]
end AnalyticMMP.TerminalMetric

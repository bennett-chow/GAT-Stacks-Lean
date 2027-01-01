/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.EntropyRescalingLimit
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Uniform entropy products and their finite-measure integral limits -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.Analysis.Integration

/-- Uniform convergence to a bounded real limit gives a common eventual
bound with one unit of slack, with no topology on the parameter set. -/
theorem eventually_abs_le_of_uniform_real_limit
    {ι X : Type*} {l : Filter ι} {S : Set X} {F : ι → X → ℝ} {G : X → ℝ}
    (h : TendstoUniformlyOn F G l S) {C : ℝ} (hG : ∀ x ∈ S, |G x| ≤ C) :
    ∀ᶠ i in l, ∀ x ∈ S, |F i x| ≤ C + 1 := by
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp h) 1 zero_lt_one] with i hi x hx
  have hd : |F i x - G x| < 1 := by
    simpa only [Real.dist_eq, abs_sub_comm] using hi x hx
  have ha := abs_sub_abs_le_abs_sub (F i x) (G x)
  linarith [hG x hx]

/-- Uniform density, actual Jacobian and signed-weight limits give a
uniform entropy-integrand limit, even when the limiting weight varies with
the parameters. Only a common bound on that limiting weight is needed. -/
theorem uniform_entropy_integrand_limit
    {ι X : Type*} {l : Filter ι} {S : Set X}
    (Z B W : ι → X → ℝ) (G w₀ : X → ℝ) {C : ℝ}
    (hZ : TendstoUniformlyOn Z G l S)
    (hB : TendstoUniformlyOn B (fun _ => (1 : ℝ)) l S)
    (hW : TendstoUniformlyOn W w₀ l S)
    (hG : ∀ x ∈ S, |G x| ≤ 1) (hw₀ : ∀ x ∈ S, |w₀ x| ≤ C) :
    TendstoUniformlyOn
      (fun i x => B i x * -(Z i x * Real.log (Z i x)) * W i x)
      (fun x => -(G x * Real.log (G x)) * w₀ x) l S := by
  let A := max 2 (C + 1)
  let F (p : ℝ × (ℝ × ℝ)) := p.2.1 * -(p.1 * Real.log p.1) * p.2.2
  have hFc : Continuous F :=
    (continuous_snd.fst.mul (Real.continuous_mul_log.comp continuous_fst).neg).mul
      continuous_snd.snd
  have hu : UniformContinuousOn F (Metric.closedBall 0 A) :=
    (isCompact_closedBall (0 : ℝ × (ℝ × ℝ)) A).uniformContinuousOn_of_continuous hFc.continuousOn
  have hactual : ∀ᶠ i in l, ∀ x ∈ S,
      (Z i x, B i x, W i x) ∈ Metric.closedBall (0 : ℝ × (ℝ × ℝ)) A := by
    filter_upwards [eventually_abs_le_of_uniform_real_limit hZ hG,
      eventually_abs_le_of_uniform_real_limit hB (fun _ _ => le_rfl),
      eventually_abs_le_of_uniform_real_limit hW hw₀] with i hz hb hw x hx
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def,
      max_le_iff, max_le_iff]
    exact ⟨(hz x hx).trans (by dsimp only [A]; norm_num),
      (hb x hx).trans (by dsimp only [A]; norm_num),
      (hw x hx).trans (le_max_right _ _)⟩
  have hlimit : ∀ x ∈ S, (G x, (1 : ℝ), w₀ x) ∈ Metric.closedBall (0 : ℝ × (ℝ × ℝ)) A := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def,
      max_le_iff, max_le_iff, norm_one]
    exact ⟨(hG x hx).trans (le_trans (by norm_num) (le_max_left _ _)),
      le_trans (by norm_num) (le_max_left _ _),
      (hw₀ x hx).trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))⟩
  have hp : TendstoUniformlyOn (fun i x => (Z i x, B i x, W i x))
      (fun x => (G x, (1 : ℝ), w₀ x)) l S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hZ) ε hε,
      (Metric.tendstoUniformlyOn_iff.mp hB) ε hε,
      (Metric.tendstoUniformlyOn_iff.mp hW) ε hε] with i hz hb hw x hx
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
    exact ⟨hz x hx, hb x hx, hw x hx⟩
  have h := UniformContinuousOn.comp_tendstoUniformlyOn_eventually hactual hlimit hu hp
  simpa only [F, one_mul] using h

/-- A uniform error on a finite-measure integration set gives a uniform
integral error over arbitrary parameter families, with actual integrability. -/
theorem uniform_setIntegral_limit_of_uniform_error
    {ι P X : Type*} [MeasurableSpace X] {l : Filter ι}
    (μ : Measure X) {S : Set X} (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    {C : Set P} (F : ι → P → X → ℝ) (G : P → X → ℝ)
    (hF : ∀ᶠ i in l, ∀ p ∈ C, IntegrableOn (F i p) S μ)
    (hG : ∀ p ∈ C, IntegrableOn (G p) S μ)
    (hlim : ∀ ε > 0, ∀ᶠ i in l, ∀ p ∈ C, ∀ x ∈ S, |F i p x - G p x| < ε) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ p ∈ C,
      |(∫ x in S, F i p x ∂μ) - ∫ x in S, G p x ∂μ| < ε := by
  let : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hμ.lt_top⟩
  intro ε hε
  let δ := ε / ((μ S).toReal + 1)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  filter_upwards [hF, hlim δ hδ] with i hi hli p hp
  rw [← integral_sub (hi p hp) (hG p hp)]
  have h := norm_integral_le_of_norm_le_const (μ := μ.restrict S)
    (C := δ) (f := fun x => F i p x - G p x) (by
      filter_upwards [ae_restrict_mem hS] with x hx
      simpa only [Real.norm_eq_abs] using (hli p hp x hx).le)
  have hsmall : δ * (μ S).toReal < ε := by
    have hv : 0 ≤ (μ S).toReal := ENNReal.toReal_nonneg
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hb : |∫ x in S, F i p x - G p x ∂μ| ≤ δ * (μ S).toReal := by
    simpa only [Real.norm_eq_abs, Measure.real, Measure.restrict_apply_univ] using h
  exact hb.trans_lt hsmall

end RicciFlow.Analysis.Integration

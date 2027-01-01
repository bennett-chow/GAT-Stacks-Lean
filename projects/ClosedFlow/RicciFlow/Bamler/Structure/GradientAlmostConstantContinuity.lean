/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.GradientAlmostConstantParameters
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # Continuous, locally uniform gradient-almost-constant error

This verifies the passive-parameter convention in Bamler III, Section 2.1,
for the actual quantitative error in `Lem_nabu_almost_constant`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

namespace RicciFlow.Bamler.Structure

/-- The actual total error vanishes at zero selfsimilarity error. -/
theorem gradientAlmostConstantBound_zero (n : ℕ) (Y ε A : ℝ) :
    gradientAlmostConstantBound n Y ε A 0 = 0 := by
  simp only [gradientAlmostConstantBound, selfsimilarPotentialComparisonBound,
    selfsimilarPotentialVariationBound, selfsimilarHeatResidualProductBound,
    gradientPotentialFluctuationBound, mul_zero, zero_mul, Real.sqrt_zero,
    zero_div, add_zero]

/-- Joint parameter continuity away from zero band tolerance. The other
parameters need no sign assumption for this algebraic statement. -/
theorem continuousAt_gradientAlmostConstantBound
    {X : Type*} [TopologicalSpace X] (n : ℕ) {Y ε A δ : X → ℝ} {x : X}
    (hY : ContinuousAt Y x) (hε : ContinuousAt ε x)
    (hA : ContinuousAt A x) (hδ : ContinuousAt δ x) (hε0 : ε x ≠ 0) :
    ContinuousAt (fun y => gradientAlmostConstantBound n (Y y) (ε y) (A y) (δ y)) x := by
  have hL : ContinuousAt (fun y => (ε y)⁻¹) x := hε.inv₀ hε0
  have hC (m : ℕ) : ContinuousAt (fun y => selfsimilarPotentialMomentBound n (Y y) m) x := by
    unfold selfsimilarPotentialMomentBound weightedPotentialLowerConstant
    fun_prop
  have hE : ContinuousAt (fun y => selfsimilarWeightedEnergyBound n (Y y) (ε y)) x := by
    have hlog : ContinuousAt (fun y => Real.log ((ε y) ^ 2 / 2)) x :=
      ((hε.pow 2).div_const 2).log (div_ne_zero (pow_ne_zero _ hε0) (by norm_num))
    unfold selfsimilarWeightedEnergyBound improvedL2TimeConstant weightedCurvatureTimeConstant
      weightedEnergySourceConstant weightedEnergyBoundaryConstant weightedPotentialLowerConstant
    fun_prop
  have hB : ContinuousAt (fun y => selfsimilarBracketSecondMomentBound n (Y y) (ε y)) x := by
    unfold selfsimilarBracketSecondMomentBound
    fun_prop
  have he : ContinuousAt
      (fun y => selfsimilarPotentialComparisonBound n (Y y) (ε y) (A y) (δ y)) x := by
    unfold selfsimilarPotentialComparisonBound
    fun_prop
  have h4 : ContinuousAt
      (fun y => selfsimilarHeatResidualProductBound n (Y y) (ε y) (A y) (δ y)) x := by
    unfold selfsimilarHeatResidualProductBound
    fun_prop
  have h5 : ContinuousAt
      (fun y => gradientPotentialFluctuationBound n (Y y) ((ε y)⁻¹) (A y) (δ y)) x := by
    unfold gradientPotentialFluctuationBound
    fun_prop
  have hv : ContinuousAt
      (fun y => selfsimilarPotentialVariationBound n (Y y) (ε y) (A y) (δ y)) x := by
    have hratio : ContinuousAt (fun y => Y y / ε y) x := hY.div hε hε0
    unfold selfsimilarPotentialVariationBound
    fun_prop
  unfold gradientAlmostConstantBound
  fun_prop

/-- Convergence to zero is locally uniform in all three passive parameters
on the natural nonzero-tolerance domain, with dimension fixed. -/
theorem tendstoLocallyUniformlyOn_gradientAlmostConstantBound_zero (n : ℕ) :
    TendstoLocallyUniformlyOn
      (fun δ (v : ℝ × ℝ × ℝ) => gradientAlmostConstantBound n v.1 v.2.1 v.2.2 δ)
      (fun _ => 0) (𝓝 (0 : ℝ)) {v : ℝ × ℝ × ℝ | v.2.1 ≠ 0} := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro η hη v hv
  have hc : ContinuousAt
      (fun w : ℝ × (ℝ × ℝ × ℝ) =>
        gradientAlmostConstantBound n w.2.1 w.2.2.1 w.2.2.2 w.1) (0, v) :=
    continuousAt_gradientAlmostConstantBound n (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) hv
  obtain ⟨ρ, hρ, hb⟩ := Metric.continuousAt_iff.mp hc η hη
  refine ⟨Metric.ball v ρ, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds v hρ), ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with δ hδ
  intro w hw
  have hdist : dist (δ, w) ((0 : ℝ), v) < ρ :=
    max_lt hδ hw
  have h := hb hdist
  simpa only [gradientAlmostConstantBound_zero, dist_comm] using h

end RicciFlow.Bamler.Structure

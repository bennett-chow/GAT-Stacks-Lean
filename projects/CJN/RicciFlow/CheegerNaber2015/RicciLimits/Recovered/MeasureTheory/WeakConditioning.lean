/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.Portmanteau
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.WeakConvergence

/-!
# Weak convergence after restriction and normalization

Positive-mass continuity sets give converging conditional probabilities. Early
zero restrictions are allowed: their canonical fallback values do not affect the
limit. No measurability of the conditioning set beyond its null frontier is used.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace MeasureTheory

/-- The canonical normalization of a nonzero restricted finite measure is its
conditional measure. -/
theorem FiniteMeasure.toMeasure_normalize_restrict_eq_cond
    {Ω : Type*} [Nonempty Ω] [MeasurableSpace Ω] (μ : FiniteMeasure Ω)
    (A : Set Ω) (hA : μ A ≠ 0) :
    ((μ.restrict A).normalize : Measure Ω) = (μ : Measure Ω)[|A] := by
  rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero (μ.restrict A)
      ((μ.restrict_nonzero_iff A).mpr hA),
    FiniteMeasure.restrict_mass, ProbabilityTheory.cond]
  ext B hB
  rw [Measure.smul_apply, Measure.smul_apply]
  simp only [FiniteMeasure.restrict_measure_eq, smul_eq_mul, ENNReal.smul_def,
    ENNReal.coe_inv hA, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]

/-- Weakly converging finite measures converge on continuity sets, including
when the limiting measure is zero. -/
theorem FiniteMeasure.tendsto_apply_of_null_frontier
    {Ω ι : Type*} [Nonempty Ω] [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    {l : Filter ι} {μs : ι → FiniteMeasure Ω} {μ : FiniteMeasure Ω}
    (hconv : Tendsto μs l (𝓝 μ)) {A : Set Ω}
    (hAfront : (μ : Measure Ω) (frontier A) = 0) :
    Tendsto (fun i => μs i A) l (𝓝 (μ A)) := by
  by_cases hμ : μ = 0
  · subst μ
    have hm := hconv.mass
    change Tendsto (fun i => μs i A) l (𝓝 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
      (fun i => (zero_le : 0 ≤ μs i A)) (fun i => (μs i).apply_le_mass A)
  · have hf : μ.normalize (frontier A) = 0 := by
      rw [μ.normalize_eq_of_nonzero hμ]
      have : μ (frontier A) = 0 := by
        apply ENNReal.coe_eq_zero.mp
        simpa only [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using hAfront
      rw [this, mul_zero]
    have hn := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto
      (FiniteMeasure.tendsto_normalize_of_tendsto hconv hμ) hf
    have hh := hconv.mass.mul hn
    simpa only [← FiniteMeasure.self_eq_mass_mul_normalize] using hh

/-- Normalized restrictions converge weakly on every positive-mass continuity
set. Positivity of the approximating masses is needed only eventually and is proved. -/
theorem FiniteMeasure.tendsto_normalize_restrict_of_null_frontier
    {Ω : Type*} [Nonempty Ω] [PseudoMetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {μs : ℕ → FiniteMeasure Ω} {μ : FiniteMeasure Ω}
    (hconv : Tendsto μs atTop (𝓝 μ)) {A : Set Ω}
    (hApos : μ A ≠ 0) (hAfront : (μ : Measure Ω) (frontier A) = 0) :
    Tendsto (fun i => ((μs i).restrict A).normalize) atTop
      (𝓝 ((μ.restrict A).normalize)) := by
  let ν := (μ.restrict A).normalize
  let νs := fun i => ((μs i).restrict A).normalize
  have hmass : Tendsto (fun i => μs i A) atTop (𝓝 (μ A)) :=
    FiniteMeasure.tendsto_apply_of_null_frontier hconv (by simpa using hAfront)
  have hmasspos : ∀ᶠ i in atTop, μs i A ≠ 0 :=
    hmass.eventually (eventually_ne_nhds hApos)
  apply tendsto_of_forall_isClosed_limsup_le'
  apply limsup_measure_closed_le_of_forall_tendsto_measure
  intro B hB hBfront
  have hfrontB : (μ : Measure Ω) (frontier B ∩ A) = 0 := by
    have hn : ν (frontier B) = 0 := by simpa using hBfront
    rw [FiniteMeasure.normalize_eq_of_nonzero (μ.restrict A)
      ((μ.restrict_nonzero_iff A).mpr (by simpa using hApos)),
      FiniteMeasure.restrict_mass,
      FiniteMeasure.restrict_apply _ _ isClosed_frontier.measurableSet] at hn
    have hB0 : μ (frontier B ∩ A) = 0 := (mul_eq_zero.mp hn).resolve_left
      (inv_ne_zero (by simpa using hApos))
    simpa only [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_zero] using
      congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) hB0
  have hnull : (μ : Measure Ω) (frontier (B ∩ A)) = 0 := by
    apply measure_mono_null (frontier_inter_subset B A)
    apply measure_union_null
    · rw [closure_eq_self_union_frontier, inter_union_distrib_left]
      exact measure_union_null hfrontB (measure_mono_null inter_subset_right hAfront)
    · exact measure_mono_null inter_subset_right hAfront
  have hnum := FiniteMeasure.tendsto_apply_of_null_frontier hconv
    (A := B ∩ A) (by simpa using hnull)
  have hr := (hmass.inv₀ hApos).mul hnum
  have hformula (ν : FiniteMeasure Ω) (hν : ν A ≠ 0) :
      (ν.restrict A).normalize B = (ν A)⁻¹ * ν (B ∩ A) := by
    rw [FiniteMeasure.normalize_eq_of_nonzero (ν.restrict A)
      ((ν.restrict_nonzero_iff A).mpr (by simpa using hν)),
      FiniteMeasure.restrict_mass, FiniteMeasure.restrict_apply _ _ hB]
  have ht : Tendsto (fun i => νs i B) atTop (𝓝 (ν B)) := by
    rw [hformula μ hApos]
    exact hr.congr' (hmasspos.mono fun i hi => (hformula (μs i) hi).symm)
  simpa only [νs, ν, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
    ENNReal.tendsto_coe.mpr ht
/-- Locally product limit measures give uniform strip bounds after conditioning
the approximating measures. The input is their unconditioned weak convergence. -/
theorem FiniteMeasure.eventually_conditional_product_strip_lt_uniform_on_compact
    {Y : Type*} [Nonempty Y] [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [SFinite ν] (S : Set Y) (hS0 : ν S ≠ 0) (hSfin : ν S ≠ ⊤)
    {μs : ℕ → FiniteMeasure (ℝ × Y)} {μ : FiniteMeasure (ℝ × Y)}
    (hconv : Tendsto μs atTop (𝓝 μ)) (a L : ℝ) (hL : 0 < L)
    (hfront : (μ : Measure (ℝ × Y)) (frontier (Ioo (a - L) (a + L) ×ˢ S)) = 0)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hcfin : c ≠ ⊤)
    (hprod : (μ : Measure (ℝ × Y)).restrict (Ioo (a - L) (a + L) ×ˢ S) =
      c • (volume.prod ν).restrict (Ioo (a - L) (a + L) ×ˢ S))
    {K : Set ℝ} (hK : IsCompact K) (r : ℝ) (hr : 0 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ t ∈ K,
      (((μs i).restrict (Ioo (a - L) (a + L) ×ˢ S)).normalize : Measure (ℝ × Y))
        {z | |z.1 - t| ≤ r} < ENNReal.ofReal (r / L + ε) := by
  let A := Ioo (a - L) (a + L) ×ˢ S
  have hmass : (μ : Measure (ℝ × Y)) A = c * (volume.prod ν) A := by
    simpa only [Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul] using
      congrArg (fun ρ : Measure (ℝ × Y) => ρ univ) hprod
  have hA : μ A ≠ 0 := by
    apply ENNReal.coe_ne_zero.mp
    rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hmass]
    apply mul_ne_zero hc0
    rw [Measure.prod_prod, Real.volume_Ioo]
    exact mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (by linarith)) hS0
  have hn := FiniteMeasure.tendsto_normalize_restrict_of_null_frontier hconv hA hfront
  have hn' := (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).mp hn
  apply FiniteMeasure.eventually_product_strip_measure_lt_uniform_on_compact
    ν S hS0 hSfin hn' a L hL _ hK r hr hε
  change ((μ.restrict A).normalize : Measure (ℝ × Y)) = (volume.prod ν)[|A]
  rw [FiniteMeasure.toMeasure_normalize_restrict_eq_cond μ A hA]
  exact ProbabilityTheory.cond_eq_of_restrict_eq_smul _ _ A hc0 hcfin hprod
end MeasureTheory

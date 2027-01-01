/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import RicciFlow.Analysis.Heat.BlowUpMoments

/-! # Shrinking chart-ball concentration supplies the terminal Dirac trace

This matches the measure bound supplied by the native regular-chart
concentration theorem. It assumes no centered second moment or measure
domination by a distinguished law.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy.Closing
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MetricSpace X] [BorelSpace X] in
/-- Local density convergence after zero extension cannot create mass.
This is the subprobability half of the regular-coordinate blow-up argument;
finite exceptional prefixes do not affect the conclusion. -/
theorem lintegral_limit_le_one_of_subprobability_densities
    (m : Measure X) (f : ℕ → X → ℝ≥0∞) (g : X → ℝ≥0∞)
    (hf : ∀ n, AEMeasurable (f n) m)
    (hconv : ∀ᵐ x ∂m, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hmass : ∀ᶠ n in atTop, ∫⁻ x, f n x ∂m ≤ 1) :
    ∫⁻ x, g x ∂m ≤ 1 := by
  calc
    ∫⁻ x, g x ∂m = ∫⁻ x, liminf (fun n => f n x) atTop ∂m := by
      apply lintegral_congr_ae
      filter_upwards [hconv] with x hx
      exact hx.liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, f n x ∂m) atTop := lintegral_liminf_le' hf
    _ ≤ 1 := by
      simpa only [liminf_const] using
        (liminf_le_liminf hmass :
          liminf (fun n => ∫⁻ x, f n x ∂m) atTop ≤ liminf (fun _ : ℕ => (1 : ℝ≥0∞)) atTop)

/-- Quantitative concentration on balls of radius `D sqrt τ`, with `D`
chosen before the small-age threshold, gives the terminal Dirac trace. -/
theorem probability_tendsto_dirac_of_shrinking_ball_concentration
    (μ : ℝ → ProbabilityMeasure X) (p : X)
    (hconcentration : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ τ : ℝ, τ ∈ Ioo 0 δ →
        1 - ENNReal.ofReal ε ≤ (μ τ : Measure X) (Metric.ball p (D * Real.sqrt τ))) :
    Tendsto μ (𝓝[>] (0 : ℝ))
      (𝓝 (⟨Measure.dirac p, Measure.dirac.isProbabilityMeasure⟩ : ProbabilityMeasure X)) := by
  have hneigh : ∀ V ∈ 𝓝 p, ∀ ε : ℝ, 0 < ε → ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (1 - ε) ≤ (μ τ : Measure X) V := by
    intro V hV ε hε
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨D, hD, δ, hδ, hbound⟩ := hconcentration ε hε
    have hsmall : 0 < min δ ((r / D) ^ 2) := by positivity
    have hid : Tendsto (fun τ : ℝ => τ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hid.eventually (gt_mem_nhds hsmall)] with τ hτ ht
    have hτδ : τ < δ := ht.trans_le (min_le_left _ _)
    have hrad : D * Real.sqrt τ < r := by
      have hh : Real.sqrt τ < r / D :=
        (Real.sqrt_lt' (div_pos hr hD)).mpr (ht.trans_le (min_le_right _ _))
      exact (mul_lt_mul_of_pos_left hh hD).trans_eq (by field_simp)
    have hm := (hbound τ ⟨hτ, hτδ⟩).trans
      (measure_mono ((Metric.ball_subset_ball hrad.le).trans hsub))
    simpa only [ENNReal.ofReal_sub 1 hε.le, ENNReal.ofReal_one] using hm
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have h := RicciFlow.Analysis.Heat.BlowUp.tendsto_integral_of_forall_mem_nhds
    (μ := fun τ => (μ τ : Measure X))
    (Eventually.of_forall fun _ => by simp) hneigh f.continuous.measurable
    (fun x => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x)
    f.continuous.continuousAt
  change Tendsto (fun τ => ∫ x, f x ∂(μ τ : Measure X)) (𝓝[>] (0 : ℝ))
    (𝓝 (∫ x, f x ∂Measure.dirac p))
  simpa only [MeasureTheory.integral_dirac] using h

/-- A subprobability limit density loses no mass if the inherited shrinking
ball estimate holds at every positive rescaled age. This first proves mass
one, and then constructs its probability rows and their terminal Dirac trace.
The prelimit chart restrictions need only be subprobabilities. -/
theorem exists_probability_rows_of_subprobability_shrinking_concentration
    (μ : ℝ → Measure X) (p : X)
    (hupper : ∀ σ : ℝ, 0 < σ → μ σ univ ≤ 1)
    (hconcentration : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧
      ∀ σ : ℝ, 0 < σ →
        1 - ENNReal.ofReal ε ≤ μ σ (Metric.ball p (D * Real.sqrt σ))) :
    ∃ ν : ℝ → ProbabilityMeasure X,
      (∀ σ : ℝ, 0 < σ → (ν σ : Measure X) = μ σ) ∧
      Tendsto ν (𝓝[>] (0 : ℝ))
        (𝓝 (⟨Measure.dirac p, Measure.dirac.isProbabilityMeasure⟩ : ProbabilityMeasure X)) := by
  classical
  have hmass (σ : ℝ) (hσ : 0 < σ) : μ σ univ = 1 := by
    apply le_antisymm (hupper σ hσ)
    by_contra hnot
    have hlt : μ σ univ < 1 := lt_of_not_ge hnot
    have hfinite : μ σ univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hupper σ hσ)
    have hreal : (μ σ univ).toReal < 1 := by
      simpa only [ENNReal.toReal_one] using
        (ENNReal.toReal_lt_toReal hfinite ENNReal.one_ne_top).mpr hlt
    let ε := (1 - (μ σ univ).toReal) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨D, _, hbound⟩ := hconcentration ε hε
    have hlow : (1 : ℝ≥0∞) ≤ μ σ univ + ENNReal.ofReal ε :=
      tsub_le_iff_right.mp ((hbound σ hσ).trans (measure_mono (subset_univ _)))
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hfinite, ENNReal.ofReal_ne_top⟩) hlow
    rw [ENNReal.toReal_one, ENNReal.toReal_add hfinite ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε.le] at h
    dsimp [ε] at h
    linarith
  let ν : ℝ → ProbabilityMeasure X := fun σ =>
    if hσ : 0 < σ then ⟨μ σ, ⟨hmass σ hσ⟩⟩
    else ⟨Measure.dirac p, Measure.dirac.isProbabilityMeasure⟩
  have hν (σ : ℝ) (hσ : 0 < σ) : (ν σ : Measure X) = μ σ := by
    have heq : ν σ = (⟨μ σ, ⟨hmass σ hσ⟩⟩ : ProbabilityMeasure X) :=
      dite_eq_left hσ
    exact congrArg (fun η : ProbabilityMeasure X => (η : Measure X)) heq
  refine ⟨ν, hν, probability_tendsto_dirac_of_shrinking_ball_concentration ν p ?_⟩
  intro ε hε
  obtain ⟨D, hD, hbound⟩ := hconcentration ε hε
  refine ⟨D, hD, 1, zero_lt_one, ?_⟩
  intro σ hσ
  rw [hν σ hσ.1]
  exact hbound σ hσ.1

end RicciFlow.VolumeDichotomy.Closing

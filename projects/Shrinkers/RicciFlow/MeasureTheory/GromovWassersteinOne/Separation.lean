/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.AmbientReduction
import RicciFlow.MeasureTheory.GromovWassersteinOne.OptimalCoupling
import RicciFlow.MeasureTheory.Measure.CouplingIsometry
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Separation of full-support metric probability spaces
-/

open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter
open scoped ENNReal Topology

universe u

namespace MeasureTheory.ProbabilityMeasure
/-- Zero Gromov–Wasserstein distance produces an actual coupling of zero
integrated distortion, by compactness of the fixed-marginal coupling set. -/
theorem exists_zero_distortion_coupling_of_gromovWassersteinOne_eq_zero
    {X Y : Type u} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (hzero : gromovWassersteinOne μ ν = 0) :
    ∃ q : Measure (X × Y), q.IsCoupling (μ : Measure X) (ν : Measure Y) ∧
      q.distanceDistortion = 0 := by
  classical
  have hsmall (n : ℕ) : gromovWassersteinOne μ ν < (1 / 2 : ℝ≥0∞)^n := by
    rw [hzero]
    exact pos_iff_ne_zero.mpr (pow_ne_zero n (by norm_num))
  choose e he using fun n => (gromovWassersteinOne_lt_iff μ ν).mp (hsmall n)
  choose qs hqs hcost using fun n => (e n).exists_coupling_cost_eq μ ν
  let q : ℕ → ProbabilityMeasure (X × Y) := fun n => ⟨qs n, (hqs n).isProbabilityMeasure⟩
  obtain ⟨qinf, hqinf, φ, hφ, hlim⟩ := (isCompact_setOf_isCoupling μ ν).tendsto_subseq
    (fun n => show (q n : Measure (X × Y)).IsCoupling (μ : Measure X) (ν : Measure Y)
      from hqs n)
  have hbound (n : ℕ) :
      (q n : Measure (X × Y)).distanceDistortion ≤ 2 * (1 / 2 : ℝ≥0∞)^n := by
    have h := Measure.distanceDistortion_le (q n : Measure (X × Y))
      (e n).isometry_left (e n).isometry_right
    change (qs n).distanceDistortion ≤ 2 * (∫⁻ p, edist ((e n).left p.1)
      ((e n).right p.2) ∂qs n) at h
    rw [hcost n] at h
    exact h.trans (mul_le_mul' le_rfl (he n).le)
  have hgeometric : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ≥0∞)^n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (show (1 / 2 : ℝ≥0∞) < 1 by norm_num))
      (Or.inr (show (2 : ℝ≥0∞) ≠ ∞ by norm_num))
  have hdist : Tendsto (fun n => (q n : Measure (X × Y)).distanceDistortion) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeometric
      (fun _ => bot_le) hbound
  refine ⟨qinf, hqinf, le_antisymm ?_ bot_le⟩
  have h := distanceDistortion_le_liminf_of_tendsto hlim
  exact h.trans_eq (hdist.comp hφ.tendsto_atTop).liminf_eq
end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory.ProbabilityMeasure
/-- An isometric embedding that carries one probability to another gives zero
Gromov–Wasserstein distance, without a full-support assumption. -/
theorem gromovWassersteinOne_eq_zero_of_isometry_map_eq
    {X Y : Type u} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) {f : X → Y}
    (hf : Isometry f) (hmap : μ.map f = ν) :
    gromovWassersteinOne μ ν = 0 := by
  refine le_antisymm ?_ (show (0 : ℝ≥0∞) ≤ gromovWassersteinOne μ ν from bot_le)
  have h := gromovWassersteinOne_le_of_isometries μ ν hf (isometry_id (α := Y))
  simpa only [hmap, ProbabilityMeasure.map_id, wassersteinOnePrimal_self] using h

/-- For full-support probabilities, zero Gromov–Wasserstein distance is
equivalent to a measure-preserving isometry of the whole underlying spaces. -/
theorem gromovWassersteinOne_eq_zero_iff_isometryEquiv
    {X Y : Type u} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    [(μ : Measure X).IsOpenPosMeasure] [(ν : Measure Y).IsOpenPosMeasure] :
    gromovWassersteinOne μ ν = 0 ↔ ∃ e : X ≃ᵢ Y, μ.map e = ν := by
  constructor
  · intro hzero
    obtain ⟨q, hq, hdist⟩ := exists_zero_distortion_coupling_of_gromovWassersteinOne_eq_zero
      μ ν hzero
    obtain ⟨e, he, _⟩ := exists_isometryEquiv_graph_of_distanceDistortion_eq_zero μ ν hq hdist
    exact ⟨e, he⟩
  · rintro ⟨e, he⟩
    exact gromovWassersteinOne_eq_zero_of_isometry_map_eq μ ν e.isometry he
end MeasureTheory.ProbabilityMeasure

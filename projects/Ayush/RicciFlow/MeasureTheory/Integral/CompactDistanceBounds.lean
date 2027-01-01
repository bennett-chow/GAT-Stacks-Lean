/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.CompactDistance
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
/-! # Actual common-marginal integrated cost convergence -/
universe u v w q a
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace MeasureTheory
/-- Uniform off-compact bounds and vanishing spatial cost imply vanishing
integrated cost under actual probabilities with a common terminal marginal.
Only a finite first moment of that marginal is required. -/
theorem tendsto_lintegral_zero_of_compact_distance_bounds
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) (y₀ : Y) (hfin : (∫⁻ y, edist y y₀ ∂ν) ≠ ∞)
    (q : ∀ n, Measure (X n × Y)) [∀ n, IsProbabilityMeasure (q n)]
    (hq : ∀ n, (q n).map Prod.snd = ν)
    (f d : ∀ n, X n × Y → ℝ≥0∞) (hd : ∀ n, Measurable (d n))
    (hcost : Tendsto (fun n => ∫⁻ z, d n z ∂q n) atTop (𝓝 0))
    (hb : ∀ K : Set Y, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ z, f n z ≤ d n z + 2 * Metric.infEDist z.2 K + ENNReal.ofReal ε) :
    Tendsto (fun n => ∫⁻ z, f n z ∂q n) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨a, ha, haε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  let δ : ℝ := (a : ℝ) / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K, hK, _, hKI⟩ := exists_isCompact_lintegral_infEDist_lt ν y₀ hfin
    (ENNReal.ofReal_pos.mpr hδ)
  have hsmall := hcost.eventually_lt_const (ENNReal.ofReal_pos.mpr hδ)
  filter_upwards [hsmall, hb K hK δ hδ] with n hn hbn
  have hdist : Measurable (fun z : X n × Y => Metric.infEDist z.2 K) :=
    Metric.continuous_infEDist.measurable.comp measurable_snd
  have hmap : (∫⁻ z : X n × Y, Metric.infEDist z.2 K ∂q n) =
      ∫⁻ y, Metric.infEDist y K ∂ν := by
    rw [← hq n]
    exact (lintegral_map Metric.continuous_infEDist.measurable measurable_snd).symm
  calc
    (∫⁻ z, f n z ∂q n) ≤ ∫⁻ z, d n z + 2 * Metric.infEDist z.2 K + ENNReal.ofReal δ ∂q n :=
      lintegral_mono hbn
    _ = ((∫⁻ z, d n z ∂q n) + 2 * ∫⁻ y, Metric.infEDist y K ∂ν) + ENNReal.ofReal δ := by
      have hsum : Measurable (fun z : X n × Y => d n z + 2 * Metric.infEDist z.2 K) :=
        (hd n).add (measurable_const.mul hdist)
      rw [lintegral_add_left hsum,
        lintegral_add_left (hd n), lintegral_const_mul 2 hdist, hmap, lintegral_const]
      simp
    _ ≤ (ENNReal.ofReal δ + 2 * ENNReal.ofReal δ) + ENNReal.ofReal δ :=
      add_le_add (add_le_add hn.le (mul_le_mul_right hKI.le 2)) le_rfl
    _ ≤ (a : ℝ≥0∞) := by
      rw [two_mul, ← ENNReal.ofReal_add hδ.le hδ.le,
        ← ENNReal.ofReal_add hδ.le (by positivity),
        ← ENNReal.ofReal_add (by positivity) hδ.le, ← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      dsimp [δ]
      linarith
    _ ≤ ε := haε.le
end MeasureTheory

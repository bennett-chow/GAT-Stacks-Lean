/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Basic

/-!
# Uniform compact regular cores from volume control

A finite adapted dominating measure and uniform completed-ball noncollapse
produce a single compact subset of the full-measure regular locus at all clocks.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Metric.MarkedRegularCore

/-- Uniform positive ball mass and a single finite dominating measure produce
one compact regular core, independent of every proper clock. All topology and
measurable-space arguments are fixed before the varying metric records. -/
theorem exists_compact_regular_core :
  ∀ (X : Type*) (tau : TopologicalSpace X),
  @T2Space X tau → @CompactSpace X tau → @TopologicalSpace.PseudoMetrizableSpace X tau →
  ∀ (m : MeasurableSpace X), @BorelSpace X tau m →
  ∀ (nu : @Measure X m), @IsFiniteMeasure X m nu →
  ∀ (G : Set X), @IsOpen X tau G → nu Gᶜ = 0 →
  ∀ (b C c N : ℝ), 0 < b → 0 < C → 0 < c → 0 < N →
  ∀ (d : ℝ → MetricSpace X) (mu : ℝ → @Measure X m),
  (∀ t ∈ Ioc 0 b, (d t).toUniformSpace.toTopologicalSpace = tau) →
  (∀ t ∈ Ioc 0 b, ∀ A : Set X, @MeasurableSet X m A →
    mu t A ≤ ENNReal.ofReal C * nu A) →
  (∀ t ∈ Ioc 0 b, ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ 1 →
    ENNReal.ofReal (c * r ^ N) ≤ mu t {y : X | (d t).dist x y < r}) →
  ∀ epsilon delta : ℝ, 0 < epsilon → 0 < delta →
    ∃ K : Set X, K ⊆ G ∧ @IsCompact X tau K ∧
      nu Kᶜ < ENNReal.ofReal delta ∧
      (∀ t ∈ Ioc 0 b, ∀ x : X, ∃ k ∈ K, (d t).dist x k < epsilon) ∧
      (Nonempty X → K.Nonempty) := by
  classical
  intro X tau hT2 hCompact hPseudo m hBorel nu hFinite G hG hGnull b C c N
    hb hC hc _hN d mu _hcompatible hdom hball epsilon delta hepsilon hdelta
  let : TopologicalSpace X := tau
  let : MeasurableSpace X := m
  let : T2Space X := hT2
  let : CompactSpace X := hCompact
  let : TopologicalSpace.PseudoMetrizableSpace X := hPseudo
  let : BorelSpace X := hBorel
  let : IsFiniteMeasure nu := hFinite
  let r : ℝ := min (epsilon / 2) (1 / 2)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hr_one : r ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hr_epsilon : r < epsilon := (min_le_left _ _).trans_lt (by linarith)
  let mass : ℝ := c * r ^ N
  have hmass : 0 < mass := mul_pos hc (Real.rpow_pos_of_pos hr N)
  let alpha : ℝ := min delta (mass / (2 * C))
  have halpha : 0 < alpha := lt_min hdelta (div_pos hmass (by positivity))
  obtain ⟨K, hKG, hK, hsmall⟩ := hG.measurableSet.exists_isCompact_sdiff_lt
    (measure_ne_top nu G) (ENNReal.ofReal_ne_zero_iff.mpr halpha)
  have hcomplement : nu Kᶜ < ENNReal.ofReal alpha := by
    have heq : Kᶜ \ Gᶜ = G \ K := by ext x; simp only [Set.mem_sdiff, mem_compl_iff]; tauto
    rw [← heq, measure_sdiff_null hGnull] at hsmall
    exact hsmall
  have hmass_bound : ENNReal.ofReal C * nu Kᶜ < ENNReal.ofReal mass := by
    calc
      _ < ENNReal.ofReal C * ENNReal.ofReal alpha :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_ne_zero_iff.mpr hC)
          ENNReal.ofReal_ne_top hcomplement
      _ = ENNReal.ofReal (C * alpha) := (ENNReal.ofReal_mul hC.le).symm
      _ < ENNReal.ofReal mass := ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨?_, hmass⟩
    have ha : alpha ≤ mass / (2 * C) := min_le_right _ _
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp ha
    nlinarith
  have hdense (t : ℝ) (ht : t ∈ Ioc 0 b) (x : X) :
      ∃ k ∈ K, (d t).dist x k < epsilon := by
    by_contra h
    push Not at h
    have hsubset : {y : X | (d t).dist x y < r} ⊆ Kᶜ := by
      intro y hy hyK
      exact (not_lt_of_ge (h y hyK)) (hy.trans hr_epsilon)
    have hlower := hball t ht x r hr hr_one
    have hupper := (measure_mono (μ := mu t) hsubset).trans
      (hdom t ht Kᶜ hK.isClosed.measurableSet.compl)
    exact (not_lt_of_ge (hlower.trans hupper)) hmass_bound
  refine ⟨K, hKG, hK, hcomplement.trans_le
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)), hdense, ?_⟩
  rintro ⟨x⟩
  obtain ⟨k, hk, _⟩ := hdense b ⟨hb, le_rfl⟩ x
  exact ⟨k, hk⟩

end Metric.MarkedRegularCore

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedVisibility
import RicciFlow.Bamler.MetricFlow.CorrespondenceMassCompactness
import RicciFlow.Bamler.MetricFlow.IntrinsicLimit

/-! # Point realization of a translated physical label in the given weak slice -/
noncomputable section
open Set Filter MeasureTheory Topology Bamler Bamler.MetricFlow
open MeasureTheory.ProbabilityMeasure
open scoped Topology ENNReal NNReal
universe u v
namespace BryantBlueprint.SteadyTranslation
variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {J : Set ℝ}
  (C : Correspondence.{u, v} F J) (μ : ∀ o, (F o).ConjugateHeatFlow)

/-- The original slice time represented by a retained correspondence time. -/
abbrev retainedSliceTime {t : ℝ} (ht : ∀ o, t ∈ C.times o) (o : Option ℕ) :
    I o := ⟨t, C.subset_domain o (ht o)⟩

/-- Local lower kernel mass near a mark, with positive later distinguished mass
at bounded distance. The later time and all constants may depend on the test radius. -/
def TranslatedRowBounds {s : ℝ} (hs : ∀ o, s ∈ C.times o)
    (z : ∀ n, (F (some n)).Slice (retainedSliceTime C hs (some n))) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ t : ℝ, ∃ ht : ∀ o, t ∈ C.times o, ∃ hst : s < t,
      ∃ (x : ∀ n, (F (some n)).Slice (retainedSliceTime C ht (some n)))
        (V : ∀ n, Set ((F (some n)).Slice (retainedSliceTime C ht (some n)))) (R : ℝ) (m : ℝ≥0∞),
      0 ≤ R ∧ 0 < m ∧ ∀ᶠ n in atTop, MeasurableSet (V n) ∧
        m ≤ ((μ (some n)).probability (retainedSliceTime C ht (some n))).toMeasure (V n) ∧
        (∀ y ∈ V n, dist (x n) y ≤ R) ∧ 1 / 2 ≤
          ((F (some n)).kernel (retainedSliceTime C hs (some n))
            (retainedSliceTime C ht (some n)) hst.le
            (x n)).real (Metric.ball (z n) r)

/-- At a retained time, each translated physical point with local cutoff heat
control has a subsequence converging to an actual point of this very weak limit.
The later visible set and time gap may be chosen separately for each test radius. -/
theorem exists_weak_point_of_translated_rows_along {s : ℝ} (hs : ∀ o, s ∈ C.times o)
    (hμ : C.StrictlyConvergesWithin hs (fun o => (μ o).probability (retainedSliceTime C hs o)))
    (z : ∀ n, (F (some n)).Slice (retainedSliceTime C hs (some n)))
    (hrows : TranslatedRowBounds C μ hs z) :
    ∀ κ : ℕ → ℕ, StrictMono κ → ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ p : (F none).Slice (retainedSliceTime C hs none),
      Tendsto (fun n => C.embedding (some (κ (σ n))) ⟨s, hs _⟩ (z (κ (σ n)))) atTop
        (𝓝 (C.embedding none ⟨s, hs none⟩ p)) := by
  intro κ hκ
  let ν : ∀ o, ProbabilityMeasure ((F o).Slice (retainedSliceTime C hs o)) :=
    fun o => (μ o).probability (retainedSliceTime C hs o)
  apply C.exists_subseq_tendsto_embedding_of_measure_ball none ⟨s, hs none⟩
    (ν none) (hμ.comp hκ.tendsto_atTop)
    (z := fun n => C.embedding (some (κ n)) ⟨s, hs _⟩ (z (κ n))) (r₀ := 1) one_pos
  intro r hr hr₁
  obtain ⟨t, ht, hst, x, V, R, m, hR, hm, hev⟩ := hrows r hr hr₁
  let b := ENNReal.ofReal (gaussianProfile (-(R / Real.sqrt (t-s))))
  refine ⟨b * m, ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (gaussianProfile_mem_Ioo _).1).ne'
    hm.ne', ?_⟩
  filter_upwards [hκ.tendsto_atTop.eventually hev] with n hn
  have h := conjugate_mass_of_bounded_distance (μ (some (κ n)))
    (retainedSliceTime C hs (some (κ n)))
    (retainedSliceTime C ht (some (κ n))) hst (sub_pos.mpr hst) le_rfl
    (x (κ n)) Metric.isOpen_ball.measurableSet
    hn.2.2.2 hn.1 hR hn.2.2.1
  have hball := (C.isometry_embedding (some (κ n)) ⟨s, hs _⟩).preimage_ball (z (κ n)) r
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (C.measurable_embedding _ _)
    Metric.isOpen_ball.measurableSet, hball]
  refine le_trans ?_ h
  exact mul_le_mul_of_nonneg_left hn.2.1 zero_le

/-- At a retained time, each translated physical point with local cutoff heat
control has a subsequence converging to an actual point of this very weak limit.
The later visible set and time gap may be chosen separately for each test radius. -/
theorem exists_weak_point_of_translated_rows {s : ℝ} (hs : ∀ o, s ∈ C.times o)
    (hμ : C.StrictlyConvergesWithin hs (fun o => (μ o).probability (retainedSliceTime C hs o)))
    (z : ∀ n, (F (some n)).Slice (retainedSliceTime C hs (some n)))
    (hrows : TranslatedRowBounds C μ hs z) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ p : (F none).Slice (retainedSliceTime C hs none),
      Tendsto (fun n => C.embedding (some (σ n)) ⟨s, hs _⟩ (z (σ n))) atTop
        (𝓝 (C.embedding none ⟨s, hs none⟩ p)) := by
  exact exists_weak_point_of_translated_rows_along C μ hs hμ z hrows id strictMono_id

end BryantBlueprint.SteadyTranslation

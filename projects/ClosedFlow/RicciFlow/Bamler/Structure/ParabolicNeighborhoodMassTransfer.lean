/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ParabolicNeighborhoodCompact
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhoodSlice
import RicciFlow.Bamler.MetricFlow.PairTimewiseProbability
import RicciFlow.MeasureTheory.WassersteinOne.AmbientPortmanteau
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! # Passing a common measure bound on P-star slices to a limit

The measured sets are whole actual slices. A bound on the original source
measures passes to the limit through compact inner approximation and ambient
portmanteau. This supplies a transfer step for the proposed correction of III's
`Lem_nu_Pstar_bound`; the required smooth-source upper bound remains a separate
mathematical input. The probability family need not be centered at the P-star
centers, allowing one common later-pole measure for a covering argument.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped Topology ENNReal NNReal
universe u v
namespace RicciFlow.Bamler.Structure

/-- A uniform bound for the original measures of enlarged source P-star slices
passes to the smaller limit slice. Strict convergence concerns the SAME supplied
probabilities and embeddings. Source neighborhood existence is carried by the
source bounds and is not assumed as a separate eventual conclusion. -/
theorem measure_parabolicNeighborhood_slice_le_of_eventually_le
    {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : Correspondence.{u, v} (fun o => (P o).flow) A}
    (hconv : MetricFlowPair.ConvergesWithinOnCompacts P C J)
    (hI : (I none).OrdConnected) (hTimes : (P none).times.OrdConnected)
    (x : ∀ o, (P o).flow.SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅)
    {T : ℝ} (hT : ∀ o, T ∈ C.times o) (hTJ : T ∈ J)
    (μ : ∀ o, ProbabilityMeasure ((P o).flow.Slice ⟨T, C.subset_domain o (hT o)⟩))
    (hμ : C.StrictlyConvergesWithin hT μ)
    {A₀ A₁ m₀ m₁ p₀ p₁ : ℝ≥0} (hA : A₀ < A₁) (hm : m₀ < m₁) (hp : p₀ < p₁)
    (hbase₀ : ((x none).time : ℝ) - m₀ ∈ (P none).times)
    (hbase₁ : ((x none).time : ℝ) - m₁ ∈ (P none).times)
    {B : ℝ≥0∞}
    (hbound : ∀ᶠ n in atTop,
      ∃ hb : ((x (some n)).time : ℝ) - m₁ ∈ (P (some n)).times,
        (μ (some n) : Measure _) {y |
          (⟨⟨T, C.subset_domain (some n) (hT (some n))⟩, y⟩ :
            (P (some n)).flow.SpaceTime) ∈
            (P (some n)).flow.parabolicNeighborhood (x (some n)) A₁ m₁ p₁ hb} ≤ B) :
    (μ none : Measure _) {y |
      (⟨⟨T, C.subset_domain none (hT none)⟩, y⟩ : (P none).flow.SpaceTime) ∈
        (P none).flow.parabolicNeighborhood (x none) A₀ m₀ p₀ hbase₀} ≤ B := by
  by_contra hbad
  have hlt := lt_of_not_ge hbad
  have hopen := (P none).flow.isOpen_parabolicNeighborhood_slice
    (x none) A₀ m₀ p₀ hbase₀ ⟨T, C.subset_domain none (hT none)⟩
  obtain ⟨K, hKsub, hK, hKmass⟩ := hopen.measurableSet.exists_lt_isCompact hlt
  have hsourceBase : ∀ᶠ n in atTop,
      ((x (some n)).time : ℝ) - m₁ ∈ (P (some n)).times :=
    hbound.mono fun _ ⟨hb, _⟩ => hb
  obtain ⟨ε, hε, hcontain⟩ :=
    exists_uniform_neighborhood_of_isCompact_parabolicNeighborhood_slice
      hconv hI hTimes x hx hT hTJ hA hm hp hbase₀ hbase₁ hsourceBase hK
      (fun _ hz => hKsub hz)
  let U : Set (C.Space ⟨T, C.subset_ambient none (hT none)⟩) :=
    ⋃ z ∈ K, Metric.ball (C.embedding none ⟨T, hT none⟩ z) ε
  have hU : IsOpen U := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hlimit : B < ((μ none).map (C.embedding none ⟨T, hT none⟩) : Measure _) U := by
    refine hKmass.trans_le ?_
    rw [toMeasure_map, Measure.map_apply (C.measurable_embedding none _) hU.measurableSet]
    exact measure_mono fun z hz => mem_iUnion.mpr
      ⟨z, mem_iUnion.mpr ⟨hz, Metric.mem_ball_self hε⟩⟩
  have hstrict : Tendsto (fun n => wassersteinOnePrimal
      ((μ (some n)).map (C.embedding (some n) ⟨T, hT (some n)⟩))
      ((μ none).map (C.embedding none ⟨T, hT none⟩))) atTop (𝓝 0) := hμ
  have hmass := eventually_lt_measure_of_tendsto_wassersteinOnePrimal hstrict hU hlimit
  obtain ⟨n, hn, hcn, hb, hbn⟩ := (hmass.and (hcontain.and hbound)).exists
  have hsource : ((μ (some n)).map (C.embedding (some n) ⟨T, hT (some n)⟩) :
      Measure _) U ≤ B := by
    rw [toMeasure_map, Measure.map_apply (C.measurable_embedding (some n) _)
      hU.measurableSet]
    refine (measure_mono ?_).trans hbn
    intro y hy
    obtain ⟨z, hy⟩ := mem_iUnion.mp hy
    obtain ⟨hzK, hyz⟩ := mem_iUnion.mp hy
    obtain ⟨_, hmem⟩ := hcn y z hzK hyz
    exact hmem
  exact (not_lt_of_ge hsource) hn

/-- For the original distinguished probabilities of the converging pairs,
strict measure convergence at the retained time follows from compact pair
convergence. The measure is independent of the P-star covering center. -/
theorem conjugate_measure_parabolicNeighborhood_slice_le_of_eventually_le
    {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : Correspondence.{u, v} (fun o => (P o).flow) A}
    (hconv : MetricFlowPair.ConvergesWithinOnCompacts P C J)
    (hI : (I none).OrdConnected) (hTimes : (P none).times.OrdConnected)
    (x : ∀ o, (P o).flow.SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅)
    {T : ℝ} (hT : ∀ o, T ∈ C.times o) (hTJ : T ∈ J)
    {A₀ A₁ m₀ m₁ p₀ p₁ : ℝ≥0} (hA : A₀ < A₁) (hm : m₀ < m₁) (hp : p₀ < p₁)
    (hbase₀ : ((x none).time : ℝ) - m₀ ∈ (P none).times)
    (hbase₁ : ((x none).time : ℝ) - m₁ ∈ (P none).times)
    {B : ℝ≥0∞}
    (hbound : ∀ᶠ n in atTop,
      ∃ hb : ((x (some n)).time : ℝ) - m₁ ∈ (P (some n)).times,
        ((P (some n)).conjugate.probability
          ⟨T, C.subset_domain (some n) (hT (some n))⟩ : Measure _) {y |
          (⟨⟨T, C.subset_domain (some n) (hT (some n))⟩, y⟩ :
            (P (some n)).flow.SpaceTime) ∈
            (P (some n)).flow.parabolicNeighborhood (x (some n)) A₁ m₁ p₁ hb} ≤ B) :
    ((P none).conjugate.probability ⟨T, C.subset_domain none (hT none)⟩ : Measure _) {y |
      (⟨⟨T, C.subset_domain none (hT none)⟩, y⟩ : (P none).flow.SpaceTime) ∈
        (P none).flow.parabolicNeighborhood (x none) A₀ m₀ p₀ hbase₀} ≤ B :=
  measure_parabolicNeighborhood_slice_le_of_eventually_le hconv hI hTimes x hx hT hTJ
    (fun o => (P o).conjugate.probability ⟨T, C.subset_domain o (hT o)⟩)
    (hconv.strictlyConvergesWithin_probability hT hTJ) hA hm hp hbase₀ hbase₁ hbound

end RicciFlow.Bamler.Structure

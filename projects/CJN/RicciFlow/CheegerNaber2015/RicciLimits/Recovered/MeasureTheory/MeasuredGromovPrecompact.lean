/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.GromovRealization
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.MeasureTheory.HausdorffMeasureLimit

/-! Finite-net compactness with actual pushforward measures and a common limit. -/
noncomputable section
open Set Metric Filter Topology TopologicalSpace Function MeasureTheory
open scoped NNReal ENNReal
namespace GromovHausdorff

/-- Uniform finite nets and two-sided mass bounds produce a compact ambient
realization and a weak measure limit through the same actual embeddings. -/
theorem exists_measured_compact_realization_subseq_of_finset_covers
    (X : ℕ → Type*) [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)] [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    (μs : ∀ n, FiniteMeasure (X n)) {c C : ℝ≥0}
    (hlower : ∀ n, c ≤ (μs n).mass) (hupper : ∀ n, (μs n).mass ≤ C)
    {D : ℝ} {u : ℕ → ℝ} {K : ℕ → ℕ} (hu : Tendsto u atTop (𝓝 0))
    (hdiam : ∀ i, diam (univ : Set (X i)) ≤ D)
    (hcover : ∀ i n, ∃ s : Finset (X i), s.card ≤ K n ∧
      ∀ y : X i, ∃ x ∈ s, dist y x < u n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z),
        let : MeasurableSpace Z := borel Z
        let : BorelSpace Z := ⟨rfl⟩
        ∃ (e : ∀ n, X (φ n) → Z), (∀ n, Isometry (e n)) ∧
          ∃ (L : NonemptyCompacts Z) (ν : FiniteMeasure Z),
            Tendsto (fun n => hausdorffDist (range (e n)) (L : Set Z)) atTop (𝓝 0) ∧
            Tendsto (fun n => (μs (φ n)).map (e n)) atTop (𝓝 ν) ∧
            c ≤ ν.mass ∧ ν.mass ≤ C ∧ (ν : Measure Z) (L : Set Z) = (ν : Measure Z) univ := by
  obtain ⟨φ, hφ, Z, mZ, cZ, e, he, L, hL⟩ :=
    exists_compact_realization_subseq_of_finset_covers X hu hdiam hcover
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  let F : ℕ → NonemptyCompacts Z := fun n =>
    ⟨⟨range (e n), isCompact_range (he n).continuous⟩, range_nonempty _⟩
  have hF : Tendsto F atTop (𝓝 L) := tendsto_iff_dist_tendsto_zero.mpr hL
  let νs (n : ℕ) : FiniteMeasure Z := (μs (φ n)).map (e n)
  have hmass (n : ℕ) : (νs n).mass = (μs (φ n)).mass := by
    simp only [νs, FiniteMeasure.mass, FiniteMeasure.map_apply _ (he n).continuous.measurable,
      MeasurableSet.univ, preimage_univ]
  have hcarried (n : ℕ) : (νs n : Measure Z) (F n : Set Z) = (νs n : Measure Z) univ := by
    change ((μs (φ n)).map (e n) : Measure Z) (range (e n)) = _
    rw [FiniteMeasure.map_apply' _ (he n).continuous.measurable.aemeasurable
      (isCompact_range (he n).continuous).isClosed.measurableSet]
    change _ = ((μs (φ n)).map (e n) : Measure Z) univ
    rw [FiniteMeasure.map_apply' _ (he n).continuous.measurable.aemeasurable MeasurableSet.univ]
    simp only [preimage_range, preimage_univ]
  obtain ⟨ν, ψ, hψ, hν, hC, hνL⟩ :=
    FiniteMeasure.exists_tendsto_subseq_of_hausdorff_of_mass_le hF νs
      (fun n => by rw [hmass]; exact hupper (φ n)) hcarried
  have hc : c ≤ ν.mass := ge_of_tendsto hν.mass
    (Eventually.of_forall (fun n => by
      change c ≤ (νs (ψ n)).mass
      rw [hmass]
      exact hlower (φ (ψ n))))
  refine ⟨φ ∘ ψ, hφ.comp hψ, Z, mZ, cZ, fun n => e (ψ n), fun n => he (ψ n),
    L, ν, ?_, ?_, hc, hC, hνL⟩
  · exact hL.comp hψ.tendsto_atTop
  · exact hν
/-- Probability measures on uniformly precompact compact metric spaces admit
measured compact realizations through the same isometric embeddings. -/
theorem exists_probability_compact_realization_subseq_of_finset_covers
    (X : ℕ → Type*) [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)] [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
    (μs : ∀ n, ProbabilityMeasure (X n))
    {D : ℝ} {u : ℕ → ℝ} {K : ℕ → ℕ} (hu : Tendsto u atTop (𝓝 0))
    (hdiam : ∀ i, diam (univ : Set (X i)) ≤ D)
    (hcover : ∀ i n, ∃ s : Finset (X i), s.card ≤ K n ∧
      ∀ y : X i, ∃ x ∈ s, dist y x < u n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z),
        let : MeasurableSpace Z := borel Z
        let : BorelSpace Z := ⟨rfl⟩
        ∃ (e : ∀ n, X (φ n) → Z), (∀ n, Isometry (e n)) ∧
          ∃ (L : NonemptyCompacts Z) (ν : ProbabilityMeasure Z),
            Tendsto (fun n => hausdorffDist (range (e n)) (L : Set Z)) atTop (𝓝 0) ∧
            Tendsto (fun n => (μs (φ n)).map (e n)) atTop (𝓝 ν) ∧
            (ν : Measure Z) (L : Set Z) = 1 := by
  obtain ⟨φ, hφ, Z, mZ, cZ, h⟩ :=
    exists_measured_compact_realization_subseq_of_finset_covers X
      (fun n => (μs n).toFiniteMeasure) (c := 1) (C := 1)
      (fun _ => by simp) (fun _ => by simp) hu hdiam hcover
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  obtain ⟨e, he, L, ν, hL, hν, hlo, hhi, hνL⟩ := h
  have hm : ν.mass = 1 := le_antisymm hhi hlo
  have hm' : (ν : Measure Z) univ = 1 := by rw [← FiniteMeasure.ennreal_mass, hm]; rfl
  let ν' : ProbabilityMeasure Z := ⟨ν, ⟨hm'⟩⟩
  refine ⟨φ, hφ, Z, mZ, cZ, e, he, L, ν', hL, ?_, ?_⟩
  · apply (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).mpr
    exact hν
  · exact hνL.trans hm'
end GromovHausdorff

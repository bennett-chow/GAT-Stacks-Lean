/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.PolishEnvelope
import RicciFlow.MeasureTheory.WassersteinOne.PrimalTopology
import RicciFlow.MeasureTheory.Measure.SupportClosedEmbedding
import RicciFlow.Bamler.MetricFlow.KernelRowCompactness
import RicciFlow.Bamler.MetricFlow.UniformGaussianEvents
import RicciFlow.Bamler.MetricFlow.CorrespondenceCost
/-! # Strict subsequential limits of backward kernel rows at a fixed time
Journal Claim 6.20.1. Let conjugate heat flows on the flows of a correspondence have embedded
probabilities converging strictly at a time `t`, and let points at varying later times carry a
uniform amount of their flow's mass in balls of a fixed radius, with a positive lower time gap.
Then the embedded backward kernel rows of the points at `t` have a subsequence converging
strictly to the embedded image of a probability on the limit slice, once their variances are
bounded.

The ambient slice need not be complete or separable: the argument runs in the Polish envelope
of the embedded slices, using main's uniform event control, Prokhorov compactness, the support
inclusion for controlled limits and journal Lemma 2.9.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
noncomputable section
namespace Bamler.MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}
  (C : Correspondence.{u, v} F A)

/-- Journal Claim 6.20.1: a subsequence of embedded backward kernel rows at a fixed time, from
points at varying later times, converges strictly to the embedded image of a probability on the
limit slice. -/
theorem exists_subseq_tendsto_kernelProbability (ν : ∀ o, (F o).ConjugateHeatFlow) {t : ℝ}
    (ht : ∀ o, t ∈ C.times o)
    (hpair : Tendsto (fun n => wassersteinOnePrimal
      (((ν (some n)).probability ⟨t, C.subset_domain _ (ht (some n))⟩).map
        (C.embedding (some n) ⟨t, ht (some n)⟩))
      (((ν none).probability ⟨t, C.subset_domain none (ht none)⟩).map
        (C.embedding none ⟨t, ht none⟩))) atTop (𝓝 0))
    (s : ∀ n, I (some n)) (hts : ∀ n, t < s n) (x : ∀ n, (F (some n)).Slice (s n))
    {R τ : ℝ} (hR : 0 ≤ R) (hτ : 0 < τ) (hgap : ∀ᶠ n in atTop, τ ≤ (s n : ℝ) - t)
    {m : ℝ≥0∞} (hm : 0 < m)
    (hball : ∀ᶠ n in atTop,
      m ≤ ((ν (some n)).probability (s n) : Measure _) (Metric.ball (x n) R))
    {V : ℝ≥0}
    (hvar : ∀ᶠ n in atTop, metricVariance
      ((F (some n)).kernel ⟨t, C.subset_domain _ (ht (some n))⟩ (s n) (hts n).le (x n))
      ((F (some n)).kernel ⟨t, C.subset_domain _ (ht (some n))⟩ (s n) (hts n).le (x n)) ≤
        V) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ μt : ProbabilityMeasure ((F none).Slice ⟨t, C.subset_domain none (ht none)⟩),
        Tendsto (fun k => wassersteinOnePrimal
          (((F (some (κ k))).kernelProbability ⟨t, C.subset_domain _ (ht (some (κ k)))⟩
            (s (κ k)) (hts (κ k)).le (x (κ k))).map
              (C.embedding (some (κ k)) ⟨t, ht (some (κ k))⟩))
          (μt.map (C.embedding none ⟨t, ht none⟩))) atTop (𝓝 0) := by
  classical
  -- the Polish envelope of the embedded slices at `t`
  let X : Option ℕ → Type u := fun o => (F o).Slice ⟨t, C.subset_domain o (ht o)⟩
  let Z := C.Space ⟨t, C.subset_ambient none (ht none)⟩
  let φ : ∀ o, X o → Z := fun o => C.embedding o ⟨t, ht o⟩
  have hφ (o : Option ℕ) : Isometry (φ o) := C.isometry_embedding o ⟨t, ht o⟩
  have : SeparableSpace (PolishEnvelope φ) :=
    separableSpace_polishEnvelope φ fun o => (hφ o).continuous
  let ψ := envelopeMap φ
  have hψ (o : Option ℕ) : Isometry (ψ o) := isometry_envelopeMap φ hφ o
  let row (n : ℕ) : ProbabilityMeasure (X (some n)) :=
    (F (some n)).kernelProbability ⟨t, C.subset_domain _ (ht (some n))⟩ (s n) (hts n).le (x n)
  let α (n : ℕ) : ProbabilityMeasure (PolishEnvelope φ) := (row n).map (ψ (some n))
  let β (o : Option ℕ) : ProbabilityMeasure (PolishEnvelope φ) :=
    ((ν o).probability ⟨t, C.subset_domain o (ht o)⟩).map (ψ o)
  have hβ : Tendsto (fun n => wassersteinOnePrimal (β (some n)) (β none)) atTop (𝓝 0) :=
    hpair.congr fun n => (wassersteinOnePrimal_map_envelopeMap φ hφ _ _).symm
  have hβw : Tendsto (fun n => β (some n)) atTop (𝓝 (β none)) :=
    tendsto_of_wassersteinOnePrimal_tendsto_zero hβ
  -- uniform control of the kernel rows by the pair probabilities
  have hctrl : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ᶠ n in atTop,
      ∀ B : Set (PolishEnvelope φ), MeasurableSet B → (β (some n)).toMeasure B < δ →
        (α n).toMeasure B ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨δ, hδ, hev⟩ := eventually_uniform_kernel_event_control atTop
      (fun n => I (some n)) (fun n => F (some n))
      (fun n => ⟨t, C.subset_domain _ (ht (some n))⟩) s hts
      (fun n => (ν (some n)).probability (s n)) x hR hτ hgap hm hball ε hε
    refine ⟨δ, hδ, hev.mono fun n hn B hB hBδ => ?_⟩
    have hpre : MeasurableSet (ψ (some n) ⁻¹' B) := (hψ _).continuous.measurable hB
    have h1 : (β (some n)).toMeasure B =
        ((F (some n)).kernel ⟨t, C.subset_domain _ (ht (some n))⟩ (s n) (hts n).le ∘ₘ
          ((ν (some n)).probability (s n) : Measure _)) (ψ (some n) ⁻¹' B) := by
      change (((ν (some n)).probability _).toMeasure.map (ψ (some n))) B = _
      rw [Measure.map_apply (hψ _).continuous.measurable hB,
        ← (ν (some n)).reproduction _ _ (hts n).le]
    have h2 := hn _ hpre (h1 ▸ hBδ)
    change (((row n).toMeasure).map (ψ (some n))) B ≤ _
    rw [Measure.map_apply (hψ _).continuous.measurable hB]
    exact h2
  -- Prokhorov in the envelope
  have hT := isTightMeasureSet_of_eventually_uniform_event_control (fun n => β (some n)) α
    (isTightMeasureSet_range_of_tendsto hβw) hctrl
  obtain ⟨ρ, κ, hκ, hρ⟩ := tendsto_subseq_of_isTightMeasureSet α hT
  -- the limit lives on the image of the limit slice
  have hsupp : ρ.toMeasure.support ⊆ (β none).toMeasure.support :=
    support_subset_of_tendsto_of_eventually_uniform_event_control ((fun n => β (some n)) ∘ κ)
      (α ∘ κ) (hβw.comp hκ.tendsto_atTop) hρ fun ε hε => by
        obtain ⟨δ, hδ, hd⟩ := hctrl ε hε
        exact ⟨δ, hδ, hκ.tendsto_atTop.eventually hd⟩
  have hrange : (β none).toMeasure.support ⊆ range (ψ none) := by
    change ((((ν none).probability ⟨t, C.subset_domain none (ht none)⟩).toMeasure).map
      (ψ none)).support ⊆ _
    rw [Measure.support_map_of_isClosedEmbedding _ (hψ none).isClosedEmbedding]
    exact image_subset_range _ _
  have hρrange : ρ.toMeasure (range (ψ none))ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (hsupp.trans hrange)) (Measure.measure_compl_support)
  -- pull the limit back to the limit slice
  have hme : MeasurableEmbedding (ψ none) := (hψ none).isClosedEmbedding.measurableEmbedding
  have hmap : (ρ.toMeasure.comap (ψ none)).map (ψ none) = ρ.toMeasure := by
    rw [hme.map_comap]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hρrange)
  have hprob : IsProbabilityMeasure (ρ.toMeasure.comap (ψ none)) := by
    constructor
    have h := congrArg (fun μ : Measure (PolishEnvelope φ) => μ univ) hmap
    simp only [Measure.map_apply hme.measurable MeasurableSet.univ, preimage_univ] at h
    rw [h, measure_univ]
  let μt : ProbabilityMeasure (X none) := ⟨ρ.toMeasure.comap (ψ none), hprob⟩
  have hρμ : ρ = μt.map (ψ none) := Subtype.ext hmap.symm
  refine ⟨κ, hκ, μt, ?_⟩
  have hvarα : ∀ᶠ n in atTop, metricVariance (α n).toMeasure (α n).toMeasure ≤ V :=
    hvar.mono fun n hn => by
      change metricVariance ((row n : Measure _).map (ψ (some n)))
        ((row n : Measure _).map (ψ (some n))) ≤ V
      rw [metricVariance_map_isometry _ _ (hψ _)]
      exact hn
  have hW := tendsto_wassersteinOnePrimal_of_tendsto_of_bounded_metricVariance hρ
    (hκ.tendsto_atTop.eventually hvarα)
  refine hW.congr fun k => ?_
  rw [hρμ]
  exact wassersteinOnePrimal_map_envelopeMap φ hφ _ _
end Bamler.MetricFlow.Correspondence

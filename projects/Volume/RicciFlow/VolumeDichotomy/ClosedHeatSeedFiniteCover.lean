/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedHeatSeedFromCompactMass

/-! # Heat comparison for overlapping pieces of a compact seed

A fixed finite partition of the seed is transported through the original
embeddings. Overlap is allowed. The same weights add up to the original
seed at the limit, including on positive-mass chart boundaries.
-/
noncomputable section
open Filter Set Function MeasureTheory
open scoped Topology BigOperators
namespace RicciFlow.VolumeDichotomy

/-- A measurable embedding transports a bounded compact continuous seed to an integrable
function for every finite target measure. -/
theorem closedKernel_integrable_extended_compact_seed {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] (b : X → Y)
    (emb : MeasurableEmbedding b) (g : X → ℝ) (hg : Continuous g) (cg : HasCompactSupport g)
    (μ : Measure Y) [IsFiniteMeasure μ] : Integrable (b.extend g 0) μ := by
  obtain ⟨D,cap⟩ := cg.exists_bound_of_continuous hg
  let B := max D 0
  have hB : 0 ≤ B := le_max_right _ _
  apply (integrable_const (μ := μ) B).mono'
    (emb.measurable_extend hg.measurable measurable_zero).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro y
  by_cases hy : y ∈ range b
  · obtain ⟨x,rfl⟩ := hy
    rw [emb.injective.extend_apply]
    exact (cap x).trans (le_max_left _ _)
  · simpa only [extend_apply' _ (0 : Y → ℝ) y hy,Pi.zero_apply,norm_zero] using hB

/-- A finite collection of weighted compact chart seeds gives the heat of
the whole seed along one sequence of original measures. Only the sum of
weights on the nonzero set enters the conclusion. -/
theorem closedKernel_heat_of_finite_weighted_chart_seeds
    {j V Y Z : Type*} [Fintype j] (X : j → Type*) [∀ i, TopologicalSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] [MeasurableSpace Y] [MeasurableSpace Z]
    (e : V → Z) (he : Injective e) (a : ∀ i, X i → V) (b : ∀ i, ℕ → X i → Y)
    (ha : ∀ i, MeasurableEmbedding (e ∘ a i)) (hb : ∀ i k, MeasurableEmbedding (b i k))
    (ν : ℕ → Measure Y) (μ : Measure Z) [IsProbabilityMeasure μ]
    (prob : ∀ᶠ k in atTop, IsProbabilityMeasure (ν k))
    (mass : ∀ i (S : Set (X i)), IsCompact S →
      Tendsto (fun k => (ν k).real (b i k '' S)) atTop (𝓝 (μ.real ((e ∘ a i) '' S))))
    (f : V → ℝ) (w : j → V → ℝ) (total : ∀ x ∈ support f, ∑ i, w i x = 1)
    (inside : ∀ i, support (w i) ⊆ range (a i)) :
    let g i (x : X i) := w i (a i x) * f (a i x)
    (∀ i, Continuous (g i)) → (∀ i, HasCompactSupport (g i)) →
      Tendsto (fun k => ∫ y, ∑ i, (b i k).extend (g i) 0 y ∂ν k) atTop
        (𝓝 (∫ z, e.extend f 0 z ∂μ)) := by
  classical
  intro g sm compact
  have value (i : j) (z : V) : (e ∘ a i).extend (g i) 0 (e z) = w i z * f z := by
    by_cases hz : z ∈ range (a i)
    · obtain ⟨x,rfl⟩ := hz
      exact (ha i).injective.extend_apply (g i) 0 x
    · have miss : e z ∉ range (e ∘ a i) := by
        rintro ⟨x,hit⟩
        exact hz ⟨x,he hit⟩
      rw [extend_apply' _ (0 : Z → ℝ) _ miss, Pi.zero_apply]
      rw [show w i z = 0 from not_not.mp (fun nz => hz (inside i nz)),zero_mul]
  have equal (z : Z) : (∑ i, (e ∘ a i).extend (g i) 0 z) = e.extend f 0 z := by
    by_cases hz : z ∈ range e
    · obtain ⟨x,rfl⟩ := hz
      simp only [value,he.extend_apply,← Finset.sum_mul]
      by_cases hf : f x = 0
      · simp only [hf,mul_zero]
      · rw [total x hf,one_mul]
    · have miss (i : j) : z ∉ range (e ∘ a i) := fun ⟨x,hx⟩ => hz ⟨a i x,hx⟩
      simp only [extend_apply' _ (0 : Z → ℝ) _ (miss _),extend_apply' _ (0 : Z → ℝ) _ hz,
        Pi.zero_apply,Finset.sum_const_zero]
  have seq (i : j) := closedKernel_extended_seed_integral_of_compact_mass (b i) (e ∘ a i)
    (hb i) (ha i) ν μ prob (mass i) (g i) (sm i) (compact i)
  have lim := tendsto_finsetSum Finset.univ fun i _ => seq i
  have integrals : (∑ i, ∫ z, (e ∘ a i).extend (g i) 0 z ∂μ) = ∫ z, e.extend f 0 z ∂μ := by
    rw [← integral_finsetSum _ (fun i _ =>
      closedKernel_integrable_extended_compact_seed _ (ha i) _ (sm i) (compact i) μ)]
    exact integral_congr_ae (.of_forall equal)
  rw [integrals] at lim
  apply lim.congr'
  filter_upwards [prob] with k hk
  let : IsProbabilityMeasure (ν k) := hk
  exact (integral_finsetSum _ (fun i _ =>
    closedKernel_integrable_extended_compact_seed _ (hb i k) _ (sm i) (compact i) (ν k))).symm

end RicciFlow.VolumeDichotomy

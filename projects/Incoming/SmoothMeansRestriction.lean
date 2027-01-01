/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted restriction of smooth averages to the resolution open.
-/
import RegularMeans

/-! # Smooth averaging measures on the full-volume open

Domination by the smooth volume makes each averaging measure vanish on the
deleted set. Pulling the measure back by inclusion therefore preserves its
mass and all test integrals. The same bound on the density works for every
retained center in the original neighborhood.
-/

noncomputable section
open Bundle Filter Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck
attribute [local instance] ComplexManifold.realIsManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

local notation "II" => 𝓘(ℝ, E)
private local instance (Ω : TopologicalSpace.Opens M) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens M) : BorelSpace Ω := ⟨rfl⟩

/-- At all centers of the resolution use probability measures on the
whole manifold to test smooth potentials with a common Hessian bound. -/
def GlobalSmoothMeans (νM : Measure M) (H : Form E M 2) : Prop :=
  ∀ y : M, ∃ q : M → ℝ, ContinuousAt q y ∧
    ∀ O ∈ 𝓝 y, ∃ W ∈ 𝓝 y, ∃ K : ℝ, 0 < K ∧
      ∀ x : M, x ∈ W → ∃ σ : Measure M, IsProbabilityMeasure σ ∧
        (∀ D : Set M, σ.real D ≤ K * νM.real D) ∧ (∀ᵐ z ∂σ, z ∈ O) ∧
        Integrable q σ ∧
        ∀ w : C^∞⟮II, M; ℝ⟯, IsSemipositive11 (H + manifoldDdc J w w.contMDiff) →
          w x + q x ≤ ∫ z : M, w z + q z ∂σ

/-- The same neighborhoods, local primitive and domination constant
give smooth averages on the open even at centers close to its boundary. -/
theorem smooth_means_restriction (Ω : TopologicalSpace.Opens M)
    {ν : Measure Ω} {νM : Measure M} [IsFiniteMeasure νM] {H : Form E M 2}
    (hnull : νM (Ω : Set M)ᶜ = 0)
    (hmap : Measure.map (Subtype.val : Ω → M) ν = νM)
    (means : GlobalSmoothMeans νM H) : SmoothMeans Ω ν H := by
  let j := (Subtype.val : Ω → M)
  change Measure.map j ν = νM at hmap
  have emb : Topology.IsOpenEmbedding j := Ω.isOpen.isOpenEmbedding_subtypeVal
  have hj : MeasurableEmbedding j := emb.measurableEmbedding
  have hr : range j = (Ω : Set M) := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact z.property
    · exact fun hy => ⟨⟨y, hy⟩, rfl⟩
  have hv (D : Set Ω) : νM (j '' D) = ν D := by
    rw [← hmap, hj.map_apply, hj.injective.preimage_image]
  intro y
  obtain ⟨q, hq, hav⟩ := means y
  refine ⟨q, hq, ?_⟩
  intro O hO
  obtain ⟨W, hW, K, hK, hw⟩ := hav O hO
  refine ⟨W, hW, K, hK, ?_⟩
  intro x hx
  obtain ⟨σ, hp, hσ, ho, hqi, hm⟩ := hw x.val hx
  let : IsProbabilityMeasure σ := hp
  have hzero : σ (Ω : Set M)ᶜ = 0 := by
    have hle := hσ (Ω : Set M)ᶜ
    rw [(measureReal_eq_zero_iff (measure_ne_top νM _)).mpr hnull, mul_zero] at hle
    exact (measureReal_eq_zero_iff (measure_ne_top σ _)).mp
      (le_antisymm hle measureReal_nonneg)
  have he : Measure.map j (σ.comap j) = σ := by
    rw [hj.map_comap, hr]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hzero)
  have hpj : MeasurePreserving j (σ.comap j) σ := ⟨hj.measurable, he⟩
  refine ⟨σ.comap j, ?_, ?_, ?_, hpj.integrable_comp_of_integrable hqi, ?_⟩
  · apply (Measure.isProbabilityMeasure_map_iff (μ := σ.comap j)
      hj.measurable.aemeasurable).mp
    rw [he]
    exact hp
  · intro D
    simpa only [Measure.real, hj.comap_apply, hv] using hσ (j '' D)
  · apply (hj.ae_map_iff (μ := σ.comap j) (p := fun z => z ∈ O)).mp
    rw [he]
    exact ho
  intro w hw'
  exact (hm w hw').trans_eq (hpj.integral_comp hj (fun z => w z + q z)).symm

end MMPCheck
end

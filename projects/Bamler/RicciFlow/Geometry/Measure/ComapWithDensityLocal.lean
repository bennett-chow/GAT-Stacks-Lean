/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Measure.PartialIsometryDensity

/-!
# Local pull-back and countable gluing of density identities

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.2,
Definition 9.11 (5) and Theorem 9.12(d): the measure-theoretic layer of the identity
`φ_t^* μ_t = v_t dg'_t` for a chart read through a local Riemannian isometry (lane FB-8 of the
flow-box plan).

Let `ν` be a measure on a measurable space `X`, and `ι₁ : M → X`, `ι₂ : N → X` measurable
embeddings of Riemannian manifolds `(M, g)`, `(N, h)`. If `ι₂^* ν = f₂ dh` and `χ` is a local
Riemannian isometry on an open `U ⊆ M` with `ι₂ ∘ χ = ι₁` on `U`, then near every point of `U` the
pull-back `ι₁^* ν` is `(f₂ ∘ χ) dg`. Local identities of this kind glue over a countable cover:
on a Lindelöf space (for instance a σ-compact or a second countable one), two measures that agree
near every point are equal.

## Main results

- `eq_of_forall_mem_nhds_restrict_eq`: on a Lindelöf space, measures whose restrictions agree on
  a neighbourhood of every point are equal.
- `eq_withDensity_of_forall_mem_nhds_restrict_eq`: the same for a density identity
  `μ = ν.withDensity f`, from local identities on measurable neighbourhoods.
- `comap_restrict_source_eq_withDensity_of_partialIsometry`: on the source of an isometric
  partial diffeomorphism `Φ` with `ι₂ ∘ Φ = ι₁`, `ι₁^* ν = (f₂ ∘ Φ) dg` when `ι₂^* ν = f₂ dh`.
- `exists_comap_restrict_eq_withDensity_of_isLocalDiffeomorphOn`: the local form for a `C^∞` local
  diffeomorphism `χ` on an open `U` with `χ^* h = g`: every point of `U` has an open neighbourhood
  `S ⊆ U` on which `ι₁^* ν = (f₂ ∘ χ) dg`.

The local statements extract the volume and push-forward steps of
`eqOn_density_of_comap_eq_withDensity` (`PartialIsometryDensity`), which compares two given
densities; here only the density of `ι₂^* ν` is given, and it need only be measurable.
-/

open Set Filter MeasureTheory Topology Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RicciFlow.Geometry.Measure

section Gluing

variable {α : Type*} [TopologicalSpace α] [LindelofSpace α] [MeasurableSpace α]

/-- **Measures that agree near every point are equal**, on a Lindelöf space (for instance a
σ-compact or a second countable space): if every point has a neighbourhood `S` with
`μ|_S = ν|_S`, then `μ = ν`. Countably many of the neighbourhoods cover the space. -/
theorem eq_of_forall_mem_nhds_restrict_eq {μ ν : Measure α}
    (h : ∀ p, ∃ S ∈ 𝓝 p, μ.restrict S = ν.restrict S) : μ = ν := by
  choose S hS hSeq using h
  obtain ⟨t, htc, htU⟩ := countable_cover_nhds hS
  exact Measure.ext_of_biUnion_eq_univ htc htU fun p _ => hSeq p

/-- **Countable gluing of local density identities**, on a Lindelöf space: if every point has a
measurable neighbourhood `S` with `μ|_S = (ν|_S).withDensity f`, then `μ = ν.withDensity f`. -/
theorem eq_withDensity_of_forall_mem_nhds_restrict_eq {μ ν : Measure α} {f : α → ℝ≥0∞}
    (h : ∀ p, ∃ S ∈ 𝓝 p, MeasurableSet S ∧ μ.restrict S = (ν.restrict S).withDensity f) :
    μ = ν.withDensity f :=
  eq_of_forall_mem_nhds_restrict_eq fun p => by
    obtain ⟨S, hS, hSm, hSeq⟩ := h p
    exact ⟨S, hS, by rw [restrict_withDensity hSm, hSeq]⟩

end Gluing

section LocalPullback

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [T2Space N] [SigmaCompactSpace N]

attribute [local instance] borelOf

/-- **Pull-back of a density along an isometric partial diffeomorphism.** Let `ι₁ : M → X`,
`ι₂ : N → X` be measurable embeddings with `ι₂^* ν = f₂ dh`, `f₂` measurable, and let `Φ` be a
partial diffeomorphism with `Φ^* h = g` and `ι₂ ∘ Φ = ι₁` on its source. Then on the source of
`Φ`, `ι₁^* ν = (f₂ ∘ Φ) dg`. -/
theorem comap_restrict_source_eq_withDensity_of_partialIsometry
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (Φ : PartialDiffeomorph I J M N 1)
    (hmetric : ∀ x ∈ Φ.source, ∀ v w : TangentSpace I x,
      g.inner x v w = h.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    {X : Type*} [MeasurableSpace X] (ν : Measure X) {ι₁ : M → X} {ι₂ : N → X}
    (h₁ : MeasurableEmbedding ι₁) (h₂ : MeasurableEmbedding ι₂)
    (hι : ∀ x ∈ Φ.source, ι₂ (Φ x) = ι₁ x) {f₂ : N → ℝ≥0∞} (hf₂ : Measurable f₂)
    (hν₂ : Measure.comap ι₂ ν = (riemannianVolumeMeasure J N h).withDensity f₂) :
    (Measure.comap ι₁ ν).restrict Φ.source =
      ((riemannianVolumeMeasure I M g).restrict Φ.source).withDensity (f₂ ∘ Φ) := by
  have := borelSpace_borelOf M
  have := borelSpace_borelOf N
  set S := Φ.source with hSdef
  set T := Φ.target with hTdef
  have hS : IsOpen S := Φ.open_source
  have hT : IsOpen T := Φ.open_target
  have hΦc : ContinuousOn Φ S := Φ.contMDiffOn_toFun.continuousOn
  have hΦsc : ContinuousOn Φ.symm T := Φ.contMDiffOn_invFun.continuousOn
  set μg := riemannianVolumeMeasure I M g with hμg
  set μh := riemannianVolumeMeasure J N h with hμh
  have : SigmaFinite μh := riemannianVolumeMeasure_sigmaFinite h
  have hsymm : AEMeasurable Φ.symm (μh.restrict T) := hΦsc.aemeasurable hT.measurableSet
  -- the volume identity of DifferentialGeometry
  have hvol : μg.restrict S = Measure.map Φ.symm (μh.restrict T) :=
    riemannianVolumeMeasure_partialIsometry g h Φ hmetric
  -- the pulled-back measures are related by the same map
  have hpull : (Measure.comap ι₁ ν).restrict S =
      Measure.map Φ.symm ((Measure.comap ι₂ ν).restrict T) := by
    ext B hB
    rw [Measure.restrict_apply hB, Measure.map_apply_of_aemeasurable
        (hΦsc.aemeasurable (μ := Measure.comap ι₂ ν) hT.measurableSet) hB,
      Measure.restrict_apply' hT.measurableSet, h₁.comap_apply, h₂.comap_apply]
    congr 1
    ext z
    constructor
    · rintro ⟨x, ⟨hxB, hxS⟩, rfl⟩
      refine ⟨Φ x, ⟨?_, Φ.toPartialEquiv.map_source hxS⟩, hι x hxS⟩
      change Φ.toPartialEquiv.symm (Φ x) ∈ B
      rw [Φ.toPartialEquiv.left_inv hxS]
      exact hxB
    · rintro ⟨y, ⟨hyB, hyT⟩, rfl⟩
      refine ⟨Φ.symm y, ⟨hyB, Φ.toPartialEquiv.map_target hyT⟩, ?_⟩
      have h1 := hι (Φ.symm y) (Φ.toPartialEquiv.map_target hyT)
      change ι₂ (Φ.toPartialEquiv (Φ.toPartialEquiv.symm y)) = ι₁ (Φ.toPartialEquiv.symm y) at h1
      change ι₁ (Φ.toPartialEquiv.symm y) = ι₂ y
      rw [← h1, Φ.toPartialEquiv.right_inv hyT]
  -- transport the density of the second chart to the first
  have hmap : Measure.map Φ.symm ((μh.restrict T).withDensity f₂) =
      (μg.restrict S).withDensity (f₂ ∘ Φ) := by
    rw [hvol]
    ext B hB
    rw [Measure.map_apply_of_aemeasurable
        (hsymm.mono_ac (withDensity_absolutelyContinuous _ _)) hB,
      withDensity_apply' _ _, withDensity_apply _ hB, ← lintegral_indicator hB,
      lintegral_map' _ hsymm]
    · rw [← lintegral_indicator₀ (hsymm.nullMeasurableSet_preimage hB)]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem hT.measurableSet] with y hy
      by_cases hyB : Φ.symm y ∈ B
      · simp only [indicator_of_mem hyB, indicator_of_mem (show y ∈ Φ.symm ⁻¹' B from hyB),
          Function.comp_apply]
        change f₂ y = f₂ (Φ.toPartialEquiv (Φ.toPartialEquiv.symm y))
        rw [Φ.toPartialEquiv.right_inv hy]
      · simp only [indicator_of_notMem hyB,
          indicator_of_notMem (show y ∉ Φ.symm ⁻¹' B from hyB)]
    · rw [← hvol]
      exact (hf₂.comp_aemeasurable (hΦc.aemeasurable hS.measurableSet)).indicator hB
  rw [hpull, hν₂, restrict_withDensity hT.measurableSet, hmap]

/-- **Local pull-back of a density along a local Riemannian isometry.** Let `ι₁ : M → X`,
`ι₂ : N → X` be measurable embeddings with `ι₂^* ν = f₂ dh`, `f₂` measurable, and let `χ` be a
`C^∞` local diffeomorphism on an open `U ⊆ M` with `χ^* h = g` and `ι₂ ∘ χ = ι₁` on `U`. Then every
`p ∈ U` has an open neighbourhood `S ⊆ U` on which `ι₁^* ν = (f₂ ∘ χ) dg`. -/
theorem exists_comap_restrict_eq_withDensity_of_isLocalDiffeomorphOn
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) {χ : M → N} {U : Set M}
    (hU : IsOpen U) (hχ : IsLocalDiffeomorphOn I J ∞ χ U)
    (hmetric : ∀ a ∈ U, ∀ v w : TangentSpace I a,
      h.inner (χ a) (mfderiv I J χ a v) (mfderiv I J χ a w) = g.inner a v w)
    {X : Type*} [MeasurableSpace X] (ν : Measure X) {ι₁ : M → X} {ι₂ : N → X}
    (h₁ : MeasurableEmbedding ι₁) (h₂ : MeasurableEmbedding ι₂) (hι : ∀ x ∈ U, ι₂ (χ x) = ι₁ x)
    {f₂ : N → ℝ≥0∞} (hf₂ : Measurable f₂)
    (hν₂ : Measure.comap ι₂ ν = (riemannianVolumeMeasure J N h).withDensity f₂)
    {p : M} (hp : p ∈ U) :
    ∃ S ⊆ U, IsOpen S ∧ p ∈ S ∧
      (Measure.comap ι₁ ν).restrict S =
        ((riemannianVolumeMeasure I M g).restrict S).withDensity (f₂ ∘ χ) := by
  have := borelSpace_borelOf M
  obtain ⟨Φ, hpΦ, hΦU, hχΦ, hΦmetric⟩ :=
    exists_partialDiffeomorph_isometric_of_isLocalDiffeomorphOn g h hU hχ hmetric hp
  refine ⟨Φ.source, hΦU, Φ.open_source, hpΦ, ?_⟩
  rw [comap_restrict_source_eq_withDensity_of_partialIsometry g h Φ hΦmetric ν h₁ h₂
    (fun x hx => by rw [← hχΦ hx]; exact hι x (hΦU hx)) hf₂ hν₂]
  refine withDensity_congr_ae ((ae_restrict_iff' Φ.open_source.measurableSet).2
    (Eventually.of_forall fun x hx => ?_))
  simp only [Function.comp_apply, hχΦ hx]

end LocalPullback

end RicciFlow.Geometry.Measure

end

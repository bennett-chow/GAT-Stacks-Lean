/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import RicciFlow.Analysis.Heat.SmoothKernelMeasure

/-!
# Densities of a pulled-back measure agree along local Riemannian isometries

Let `ν` be a measure on a measurable space `X`, and let `ι₁ : M → X`, `ι₂ : N → X` be measurable
embeddings of two Riemannian manifolds `(M, g)` and `(N, h)` such that the pullbacks of `ν` have
continuous densities: `ι₁^* ν = f₁ dg` and `ι₂^* ν = f₂ dh`. If `χ` is a local Riemannian
isometry (a `C^∞` local diffeomorphism with `χ^* h = g`) on an open set `U ⊆ M` with
`ι₂ ∘ χ = ι₁` on `U`, then `f₁ = f₂ ∘ χ` on `U`: the density does not depend on the chart.

This is the measure-theoretic input of the chart-independence of the heat kernel on the regular
part of a metric flow (Bamler, *Compactness theory of the space of super Ricci flows*, journal
Theorem 9.12(f)): the volume measure `dg_s` of a regular slice is defined chart-wise, and slice
transitions of regular charts are local Riemannian isometries.

## Main results

- `exists_partialDiffeomorph_isometric_of_isLocalDiffeomorphOn`: around each point of `U`, a
  local isometric diffeomorphism restricts to a partial diffeomorphism of class `C¹` with source
  in `U` and the same metric identity.
- `eqOn_density_of_comap_eq_withDensity`: the density identity on the source of an isometric
  partial diffeomorphism, from the volume identity of DifferentialGeometry
  (`riemannianVolumeMeasure_partialIsometry`).
- `eqOn_density_of_isLocalDiffeomorphOn`: the density identity on `U`.
-/

open Set Filter MeasureTheory Topology Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RicciFlow.Geometry.Measure

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

attribute [local instance] borelOf

/-- **Restriction of a partial diffeomorphism** to an open subset `U` of the model, with source
`Φ.source ∩ U`, at the smoothness level `k ≤ n`. -/
def restrOpenPartialDiffeomorph {n k : WithTop ℕ∞} (Φ : PartialDiffeomorph I J M N n)
    {U : Set M} (hU : IsOpen U) (hk : k ≤ n) : PartialDiffeomorph I J M N k where
  toPartialEquiv := Φ.toPartialEquiv.restr U
  open_source := Φ.open_source.inter hU
  open_target := Φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Φ.open_target hU
  contMDiffOn_toFun := (Φ.contMDiffOn_toFun.of_le hk).mono inter_subset_left
  contMDiffOn_invFun := (Φ.contMDiffOn_invFun.of_le hk).mono inter_subset_left

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The source of a restricted partial diffeomorphism. -/
@[simp] theorem restrOpenPartialDiffeomorph_source {n k : WithTop ℕ∞}
    (Φ : PartialDiffeomorph I J M N n) {U : Set M} (hU : IsOpen U) (hk : k ≤ n) :
    (restrOpenPartialDiffeomorph Φ hU hk).source = Φ.source ∩ U :=
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- A restricted partial diffeomorphism has the same values. -/
@[simp] theorem restrOpenPartialDiffeomorph_apply {n k : WithTop ℕ∞}
    (Φ : PartialDiffeomorph I J M N n) {U : Set M} (hU : IsOpen U) (hk : k ≤ n) (x : M) :
    restrOpenPartialDiffeomorph Φ hU hk x = Φ x :=
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- **Isometric partial diffeomorphisms from a local isometric diffeomorphism.** If `χ` is a `C^∞`
local diffeomorphism on an open set `U` with `χ^* h = g` on `U`, then every `p ∈ U` lies in the
source of a partial diffeomorphism `Φ` of class `C¹` with source in `U`, equal to `χ` on its
source, with `Φ^* h = g` on its source. -/
theorem exists_partialDiffeomorph_isometric_of_isLocalDiffeomorphOn
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) {χ : M → N} {U : Set M}
    (hU : IsOpen U) (hχ : IsLocalDiffeomorphOn I J ∞ χ U)
    (hmetric : ∀ a ∈ U, ∀ v w : TangentSpace I a,
      h.inner (χ a) (mfderiv I J χ a v) (mfderiv I J χ a w) = g.inner a v w)
    {p : M} (hp : p ∈ U) :
    ∃ Φ : PartialDiffeomorph I J M N 1, p ∈ Φ.source ∧ Φ.source ⊆ U ∧ EqOn χ Φ Φ.source ∧
      ∀ x ∈ Φ.source, ∀ v w : TangentSpace I x,
        g.inner x v w = h.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w) := by
  obtain ⟨Ψ, hpΨ, hχΨ⟩ := hχ ⟨p, hp⟩
  let Φ : PartialDiffeomorph I J M N 1 := restrOpenPartialDiffeomorph Ψ hU (by norm_num)
  have hsrc : Φ.source = Ψ.source ∩ U := rfl
  have hEq : EqOn χ Φ Φ.source := fun x hx => hχΨ hx.1
  refine ⟨Φ, ⟨hpΨ, hp⟩, inter_subset_right, hEq, fun x hx v w => ?_⟩
  have hopen : IsOpen Φ.source := Φ.open_source
  have hev : (Φ : M → N) =ᶠ[𝓝 x] χ :=
    Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy => (hEq hy).symm
  rw [hev.mfderiv_eq, ← hEq hx]
  exact (hmetric x (hsrc ▸ hx).2 v w).symm

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [T2Space N] [SigmaCompactSpace N]

/-- **Densities of a pulled-back measure agree along an isometric partial diffeomorphism.** Let
`ι₁ : M → X`, `ι₂ : N → X` be measurable embeddings with `ι₁^* ν = f₁ dg`, `ι₂^* ν = f₂ dh`, `f₁`,
`f₂` continuous, and let `Φ` be a partial diffeomorphism with `Φ^* h = g` and `ι₂ ∘ Φ = ι₁` on its
source. Then `f₁ = f₂ ∘ Φ` on the source of `Φ`. -/
theorem eqOn_density_of_comap_eq_withDensity
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (Φ : PartialDiffeomorph I J M N 1)
    (hmetric : ∀ x ∈ Φ.source, ∀ v w : TangentSpace I x,
      g.inner x v w = h.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    {X : Type*} [MeasurableSpace X] (ν : Measure X) {ι₁ : M → X} {ι₂ : N → X}
    (h₁ : MeasurableEmbedding ι₁) (h₂ : MeasurableEmbedding ι₂)
    (hι : ∀ x ∈ Φ.source, ι₂ (Φ x) = ι₁ x) {f₁ : M → ℝ≥0∞} {f₂ : N → ℝ≥0∞}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hν₁ : Measure.comap ι₁ ν = (riemannianVolumeMeasure I M g).withDensity f₁)
    (hν₂ : Measure.comap ι₂ ν = (riemannianVolumeMeasure J N h).withDensity f₂) :
    EqOn f₁ (f₂ ∘ Φ) Φ.source := by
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
  have : μg.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have : SigmaFinite μg := riemannianVolumeMeasure_sigmaFinite g
  have : SigmaFinite μh := riemannianVolumeMeasure_sigmaFinite h
  have hsymm : AEMeasurable Φ.symm (μh.restrict T) := hΦsc.aemeasurable hT.measurableSet
  -- the volume identity of DifferentialGeometry
  have hvol : μg.restrict S = Measure.map Φ.symm (μh.restrict T) :=
    riemannianVolumeMeasure_partialIsometry g h Φ hmetric
  -- the pulled-back measures are related by the same map
  have hpull : (μg.withDensity f₁).restrict S =
      Measure.map Φ.symm ((μh.withDensity f₂).restrict T) := by
    rw [← hν₁, ← hν₂]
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
      exact ((hf₂.comp_continuousOn hΦc).aemeasurable hS.measurableSet).indicator hB
  have hdens : (μg.restrict S).withDensity f₁ = (μg.restrict S).withDensity (f₂ ∘ Φ) := by
    rw [← restrict_withDensity hS.measurableSet, hpull,
      restrict_withDensity hT.measurableSet, hmap]
  have hae : f₁ =ᵐ[μg.restrict S] f₂ ∘ Φ :=
    (withDensity_eq_iff_of_sigmaFinite hf₁.measurable.aemeasurable
      ((hf₂.comp_continuousOn hΦc).aemeasurable hS.measurableSet)).1 hdens
  exact Measure.eqOn_open_of_ae_eq hae hS hf₁.continuousOn (hf₂.comp_continuousOn hΦc)

/-- **Densities of a pulled-back measure agree along a local Riemannian isometry.** Let
`ι₁ : M → X`, `ι₂ : N → X` be measurable embeddings with `ι₁^* ν = f₁ dg`, `ι₂^* ν = f₂ dh`,
`f₁`, `f₂` continuous, and let `χ` be a `C^∞` local diffeomorphism on an open `U ⊆ M` with
`χ^* h = g` and `ι₂ ∘ χ = ι₁` on `U`. Then `f₁ = f₂ ∘ χ` on `U`. -/
theorem eqOn_density_of_isLocalDiffeomorphOn
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) {χ : M → N} {U : Set M}
    (hU : IsOpen U) (hχ : IsLocalDiffeomorphOn I J ∞ χ U)
    (hmetric : ∀ a ∈ U, ∀ v w : TangentSpace I a,
      h.inner (χ a) (mfderiv I J χ a v) (mfderiv I J χ a w) = g.inner a v w)
    {X : Type*} [MeasurableSpace X] (ν : Measure X) {ι₁ : M → X} {ι₂ : N → X}
    (h₁ : MeasurableEmbedding ι₁) (h₂ : MeasurableEmbedding ι₂)
    (hι : ∀ x ∈ U, ι₂ (χ x) = ι₁ x) {f₁ : M → ℝ≥0∞} {f₂ : N → ℝ≥0∞}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hν₁ : Measure.comap ι₁ ν = (riemannianVolumeMeasure I M g).withDensity f₁)
    (hν₂ : Measure.comap ι₂ ν = (riemannianVolumeMeasure J N h).withDensity f₂) :
    EqOn f₁ (f₂ ∘ χ) U := by
  intro p hp
  obtain ⟨Φ, hpΦ, hΦU, hχΦ, hΦmetric⟩ :=
    exists_partialDiffeomorph_isometric_of_isLocalDiffeomorphOn g h hU hχ hmetric hp
  have key := eqOn_density_of_comap_eq_withDensity g h Φ hΦmetric ν h₁ h₂
    (fun x hx => (hχΦ hx) ▸ hι x (hΦU hx)) hf₁ hf₂ hν₁ hν₂ hpΦ
  simpa only [Function.comp_apply, hχΦ hpΦ] using key

end RicciFlow.Geometry.Measure

end

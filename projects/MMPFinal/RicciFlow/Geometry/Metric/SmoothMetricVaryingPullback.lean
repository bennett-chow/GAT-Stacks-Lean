/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothTensorVaryingPullback
import RicciFlow.Geometry.Manifold.SmoothTensorDescentNaturality

/-!
# Joint smooth-topology metric pullback along local diffeomorphisms

The map carrier is the ordinary subtype of actual smooth local diffeomorphisms,
with topology inherited from the named smooth mapping topology. The metric is
literally the pinned `localPullMetric`; its tensor realization is the actual
two-slot pullback, so every spatial order is retained.
-/
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.SmoothRiemannianMetric

variable {E M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  [TopologicalSpace P]

/-- Families of actual local diffeomorphisms and metrics pull back continuously. -/
theorem continuous_localPullMetric_of_continuous
    (π₀ : P → {π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯ |
      IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π})
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hπ : Continuous[_, TopologicalSpace.induced Subtype.val
      SmoothManifoldMapTopology.topology] π₀) (hg : Continuous g) :
    Continuous (fun p => localPullMetric (g p) (π₀ p).val (π₀ p).property) := by
  let := SmoothManifoldMapTopology.topology (E := E) (M := M) (F := E) (N := N)
  apply (continuous_iff_metricTensorField _).mpr
  have h := SmoothTensorTopology.continuous_localPullback_of_continuous
    (fun p => (π₀ p).val) (fun p => metricTensorField (g p))
    (continuous_subtype_val.comp hπ) (continuous_metricTensorField.comp hg)
  exact h.congr (fun p => (metricTensorField_localPullMetric
    (π₀ p).val (π₀ p).property (g p)).symm)

/-- The pinned metric pullback is jointly continuous on the genuine local-diffeomorphism subtype. -/
theorem continuous_localPullMetric_joint :
    let := SmoothManifoldMapTopology.topology (E := E) (M := M) (F := E) (N := N)
    Continuous (fun q : {π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯ |
        IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π} × SmoothRiemannianMetric 𝓘(ℝ, E) N =>
      localPullMetric q.2 q.1.val q.1.property) := by
  let := SmoothManifoldMapTopology.topology (E := E) (M := M) (F := E) (N := N)
  exact continuous_localPullMetric_of_continuous Prod.fst Prod.snd continuous_fst continuous_snd

/-- Actual metric pullback preserves simultaneous convergence along every filter. -/
theorem tendsto_localPullMetric {ι : Type*} {l : Filter ι}
    {π₀ : ι → {π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯ |
      IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π}}
    {π₁ : {π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯ |
      IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π}}
    {g : ι → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {g₁ : SmoothRiemannianMetric 𝓘(ℝ, E) N}
    (hπ : Tendsto π₀ l (@nhds _
      (TopologicalSpace.induced Subtype.val SmoothManifoldMapTopology.topology) π₁))
    (hg : Tendsto g l (𝓝 g₁)) :
    Tendsto (fun i => localPullMetric (g i) (π₀ i).val (π₀ i).property) l
      (𝓝 (localPullMetric g₁ π₁.val π₁.property)) := by
  let := SmoothManifoldMapTopology.topology (E := E) (M := M) (F := E) (N := N)
  have h := (continuous_localPullMetric_joint (E := E) (M := M) (N := N)).tendsto (π₁, g₁)
  have hh : Tendsto (fun i => (π₀ i, g i)) l (𝓝 (π₁, g₁)) := hπ.prodMk_nhds hg
  have hresult := h.comp hh
  dsimp only [Function.comp_def] at hresult
  exact hresult

end DifferentialGeometry.SmoothRiemannianMetric

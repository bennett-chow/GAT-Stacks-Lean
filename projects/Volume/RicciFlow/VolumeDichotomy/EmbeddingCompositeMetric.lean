/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.EmbeddingCutoff

/-! # Actual metric identity under the two geometric comparison maps -/
noncomputable section
open Set Function DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {D M N : Type*} [TopologicalSpace D] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E D] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ D] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space D] [T2Space M] [T2Space N]

/-- The actual composite of the outer embedding and original inner partial map. -/
def embeddingComposite (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞)
    (f : D → M) (hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (hi : Injective f) (p : D) :
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) D N ∞ :=
  (embeddingPartialDiffeomorph f hf hi p).trans Φ

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ D]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space D] [T2Space M] [T2Space N] in
@[simp]
theorem embeddingComposite_apply (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞)
    (f : D → M) (hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (hi : Injective f) (p y : D) :
    embeddingComposite Φ f hf hi p y = Φ (f y) := by
  change Φ (embeddingPartialDiffeomorph f hf hi p y) = _
  rw [embeddingPartialDiffeomorph_apply]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ D]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space D] [T2Space M] [T2Space N] in
@[simp]
theorem mem_embeddingComposite_source (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞)
    (f : D → M) (hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (hi : Injective f) (p y : D) :
    y ∈ (embeddingComposite Φ f hf hi p).source ↔ f y ∈ Φ.source := by
  change (y ∈ (embeddingPartialDiffeomorph f hf hi p).source ∧
    embeddingPartialDiffeomorph f hf hi p y ∈ Φ.source) ↔ _
  rw [embeddingPartialDiffeomorph_source,embeddingPartialDiffeomorph_apply]
  simp

omit [T2Space M] [T2Space N] in
/-- The actual pullback metric in the common reference chart agrees with the
actual closed metric under the composite comparison, including its derivative. -/
theorem embeddingComposite_metric_inner
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞)
    (f : D → M) (hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (hi : Injective f) (p y : D)
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hfy : f y ∈ Φ.source)
    (hm : ∀ v w : TangentSpace 𝓘(ℝ, E) (f y), G.inner (f y) v w =
      g.inner (Φ (f y)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (f y) v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (f y) w)) (v w : TangentSpace 𝓘(ℝ, E) y) :
    (localPullMetric G f hf).inner y v w =
      g.inner (embeddingComposite Φ f hf hi p y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (embeddingComposite Φ f hf hi p) y v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (embeddingComposite Φ f hf hi p) y w) := by
  have he : (embeddingComposite Φ f hf hi p : D → N) = Φ ∘ f :=
    funext (embeddingComposite_apply Φ f hf hi p)
  rw [he,mfderiv_comp y (Φ.mdifferentiableAt (by simp) hfy)
    (hf.mdifferentiable (by simp) y),ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    localPullMetric_inner]
  exact hm _ _

end RicciFlow.VolumeDichotomy

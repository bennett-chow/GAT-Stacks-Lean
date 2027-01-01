/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Coordinates

/-! # Transition maps between two charts on the same physical slice -/
noncomputable section
open Set Function DifferentialGeometry
open scoped Topology Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

/-- Where the first physical chart lands in the second, the unique change of
spatial coordinates is a local diffeomorphism. It pulls back the second
chart's metric to the first chart's metric for every physical metric. -/
theorem closedSlice_exists_isometric_transition
    {d e : ℕ} {A B : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin d)) A]
    [IsManifold (𝓡 d) ∞ A] [T2Space A] [TopologicalSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin e)) B] [IsManifold (𝓡 e) ∞ B] [T2Space B]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    (a : A → N) (b : B → N) (ha : IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ a)
    (hb : IsLocalDiffeomorph (𝓡 e) 𝓘(ℝ, E) ∞ b) (hi : Injective b)
    (hc : range a ⊆ range b) :
    ∃ φ : A → B, ∃ hφ : IsLocalDiffeomorph (𝓡 d) (𝓡 e) ∞ φ,
      b ∘ φ = a ∧ (∀ u : A → B, b ∘ u = a → u = φ) ∧
      ∀ g : SmoothRiemannianMetric 𝓘(ℝ, E) N,
        localPullMetric (localPullMetric g b hb) φ hφ = localPullMetric g a ha := by
  classical
  choose φ h using fun y => hc (mem_range_self y)
  have hcomp : b ∘ φ = a := funext h
  have he : _root_.Topology.IsOpenEmbedding b :=
    .of_continuous_injective_isOpenMap hb.contMDiff.continuous hi hb.isOpenMap
  have hφc : Continuous φ :=
    he.isEmbedding.isInducing.continuous_iff.mpr (hcomp.symm ▸ ha.contMDiff.continuous)
  have hφ : IsLocalDiffeomorph (𝓡 d) (𝓡 e) ∞ φ := fun y =>
    IsLocalDiffeomorphAt.of_comp_left (hb (φ y)) (hcomp.symm ▸ ha y) hφc.continuousAt
  refine ⟨φ, hφ, hcomp, ?_, ?_⟩
  · intro u hu
    exact funext fun y => hi (congrFun (hu.trans hcomp.symm) y)
  · intro g
    rw [localPullMetric_comp g b φ hb hφ (hcomp.symm ▸ ha)]
    congr 1

end RicciFlow.VolumeDichotomy

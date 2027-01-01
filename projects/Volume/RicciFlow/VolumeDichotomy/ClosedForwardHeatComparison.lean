/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PengLuKernelCompactness

/-! # Restriction and cofinal reindexing preserve the assigned comparisons -/
noncomputable section
open Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  {l H : ℝ} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
  {g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
  {Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞}

/-- A smaller time window keeps the original reference, extension metrics,
and prescribed embeddings. -/
def InnerKernelComparison.closedForward_restrictTime
    (cmp : InnerKernelComparison l H G g Φ) {a b : ℝ} (hw : Icc a b ⊆ Icc l H) :
    InnerKernelComparison a b G g Φ where
  reference := cmp.reference
  extensionMetric := cmp.extensionMetric
  agrees := by
    intro C hC
    filter_upwards [cmp.agrees C hC] with j hj
    obtain ⟨U,hU,hCU,hUs,he⟩ := hj
    exact ⟨U,hU,hCU,hUs,fun s hs => he s (hw hs)⟩
  jets := by
    intro C hC m η hη
    filter_upwards [cmp.jets C hC m η hη] with j hj
    exact fun s hs => hj s (hw hs)

/-- Discarding finitely many rows or taking a cofinal subsequence retains the
same comparison data, rather than selecting new spatial charts. -/
def InnerKernelComparison.closedForward_reindex
    (cmp : InnerKernelComparison l H G g Φ) (σ : ℕ → ℕ)
    (hσ : Tendsto σ atTop atTop) :
    InnerKernelComparison l H G (fun j => g (σ j)) (fun j => Φ (σ j)) where
  reference := cmp.reference
  extensionMetric := fun j => cmp.extensionMetric (σ j)
  agrees := fun C hC => hσ.eventually (cmp.agrees C hC)
  jets := fun C hC m η hη => hσ.eventually (cmp.jets C hC m η hη)

end RicciFlow.VolumeDichotomy

/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Analysis.Heat.Evolving.HeatSolutionInitialEstimate
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityConsumerLemmas
import RicciFlow.Analysis.Heat.EvolvingKernelRestriction

/-! # Genuine bounded closed forward evolutions and their initial estimate -/
noncomputable section
open Set Function DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [CompactSpace N]

/-- The actual closed kernel evolution preserves the datum's constant range,
is smooth through its original initial slice, and has the quantitative initial
estimate paid by the actual all-band Laplacian bound. -/
theorem closedForward_kernel_evolution
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {K : KernelFunction N}
    {L H a b C D : ℝ} (hK : IsEvolvingHeatKernel g L H K)
    (ha : L ≤ a) (hab : a < b) (hb : b ≤ H)
    {φ : N → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (hφrange : ∀ x, φ x ∈ Icc 0 C)
    (hΔ : ∀ t ∈ Icc a b, ∀ x,
      |laplacian (LeviCivita (g t)) (g t) φ x| ≤ D) :
    let u := kernelEvolution g K a φ
    IsHeatSolution g a b φ u ∧
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry u) (Icc a b ×ˢ univ) ∧
      (∀ t ∈ Icc a b, ∀ x, u t x ∈ Icc 0 C) ∧
      (∀ t ∈ Icc a b, ∀ x, |u t x-φ x| ≤ D*(t-a)) := by
  intro u
  have haH : a ∈ Ico L H := ⟨ha, hab.trans_le hb⟩
  have hu : IsHeatSolution g a b φ u := (hK.solvesContinuousData a haH φ hφ.continuous).mono hb
  refine ⟨hu, ?_, ?_, ?_⟩
  · exact (hK.smoothInitial a haH φ hφ).mono
      (Set.prod_mono (fun t ht => ⟨ht.1, ht.2.trans hb⟩) Subset.rfl)
  · intro t ht x
    exact ⟨kernelEvolution_nonneg g hK ha ht.1 (ht.2.trans hb) (fun y => (hφrange y).1) x,
      kernelEvolution_le g hK ha ht.1 (ht.2.trans hb) hφ.continuous
        (fun y => (hφrange y).2) x⟩
  · apply hu.abs_sub_initial_le (hφ.of_le (by decide)) D
    intro t ht x
    exact hΔ t (Ioo_subset_Icc_self ht) x

end RicciFlow.VolumeDichotomy

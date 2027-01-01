/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialAdjointEvolution
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelWeakEarlier

/-!
# Uniform potential-kernel diagonal laws over the whole time slab

One short-time modulus works for all admissible endpoint times and all
remaining spatial points, for each continuous signed test function.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Parabolic
namespace RicciFlow.Analysis.Heat.Evolving
open Pseudolocality
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual adjoint evolution approaches its input uniformly over every
terminal time in the original compact slab and every spatial point. -/
theorem IsEvolvingPotentialKernel.uniform_adjoint_short_time
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {K : KernelFunction M} (hK : IsEvolvingPotentialKernel g Q a b K)
    (hab : a < b) (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : RicciFlow.Analysis.Parabolic.PotentialLocallySmoothOn (I := I) Q a b)
    (φ : M → ℝ) (hφ : Continuous φ) :
    ∀ ε > 0, ∃ δ > 0, ∀ T ∈ Ioc a b, ∀ s ∈ Icc a T, T - s < δ → ∀ y,
      dist (adjointEvolution g K T φ s y) (φ y) < ε := by
  obtain ⟨L, hL, _⟩ := exists_reverse_adjoint_kernel hK hab hg hQ 0
  have hgR := hg.reverse 0
  have hQR := potentialLocallySmoothOn_reverse_adjoint hab hg hQ 0
  intro ε hε
  obtain ⟨δ, hδ, hshort⟩ := hL.toIsClassicalPotentialKernelCore.uniform_short_time
    (by linarith) hgR hQR φ hφ ε hε
  refine ⟨δ, hδ, ?_⟩
  intro T hT s hs hgap y
  have hh := hshort (0 - T) ⟨by linarith [hT.2], by linarith [hT.1]⟩
    (0 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith) y
  rw [hK.adjointEvolution_eq_reverse hL hg hQ hT hs φ y]
  exact hh

/-- Both actual approximate-identity laws hold with one modulus uniform in
all admissible initial and terminal times and all remaining spatial poles. -/
theorem IsEvolvingPotentialKernel.uniform_diagonal
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {K : KernelFunction M} (hK : IsEvolvingPotentialKernel g Q a b K)
    (hab : a < b) (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : RicciFlow.Analysis.Parabolic.PotentialLocallySmoothOn (I := I) Q a b)
    (φ : M → ℝ) (hφ : Continuous φ) :
    ∀ ε > 0, ∃ δ > 0, ∀ s t, a ≤ s → s < t → t ≤ b → t - s < δ →
      (∀ x, dist (∫ y, K x t y s * φ y ∂sliceVolume g s) (φ x) < ε) ∧
      (∀ y, dist (∫ x, K x t y s * φ x ∂sliceVolume g t) (φ y) < ε) := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, hforward⟩ := hK.toIsClassicalPotentialKernelCore.uniform_short_time
    hab hg hQ φ hφ ε hε
  obtain ⟨δ₂, hδ₂, hreverse⟩ := hK.uniform_adjoint_short_time hab hg hQ φ hφ ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro s t has hst htb hgap
  constructor
  · intro x
    simpa only [kernelEvolution, ite_eq_right hst.ne'] using
      hforward s ⟨has, hst.trans_le htb⟩ t ⟨hst.le, htb⟩
        (hgap.trans_le (min_le_left _ _)) x
  · intro y
    simpa only [adjointEvolution, ite_eq_right hst.ne] using
      hreverse t ⟨has.trans_lt hst, htb⟩ s ⟨has, hst.le⟩
        (hgap.trans_le (min_le_right _ _)) y

end RicciFlow.Analysis.Heat.Evolving

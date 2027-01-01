/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelObservationBoxGeometry

/-! # Eventual bounds for the retained kernels in each observation box -/
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff NNReal
namespace RicciFlow.Analysis.Heat.Evolving.KernelObservationBox
universe u
variable {E F H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ}

/-- Every observation box has eventual smoothness and all-order bounds for the
same original scalar kernel sequence, with a separate finite prefix allowed. -/
theorem eventual_smoothness_and_bounds
    (B : KernelObservationBox I M a b) (hn : 0 < Module.finrank ℝ E)
    (hg : LocallySmoothOn g (Icc a b))
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (hcover : ∀ K : Set M, IsCompact K → ∃ n, ∀ i ≥ n, K ⊆ interior (L i)) :
    (∀ᶠ i in atTop,
      ContDiffOn ℝ ∞ (kernelUncurry (A i).pullbackKernel ∘ B.pointMap) B.derivativeDomain) ∧
      ∀ k, ∃ D : ℝ≥0, ∀ᶠ i in atTop, ∀ w ∈ B.observationSet,
        ‖iteratedFDerivWithin ℝ k
          (kernelUncurry (A i).pullbackKernel ∘ B.pointMap) B.derivativeDomain w‖ ≤ D := by
  have hab : a < b := B.a_lt_earlier.trans
    (B.earlier_lt_buffer.trans (B.buffers_separated.trans (B.buffer_lt_later.trans B.later_lt_b)))
  have hb := eventual_core_joint_smoothness_and_bounds
    (J := J) (c := -B.earlierBuffer) (c₁ := -B.earlier) (d := -a)
    (l := B.laterBuffer) (l₁ := B.later) (h := b)
    g hn hab hg (by simp)
    (by linarith [B.buffers_separated, B.buffer_lt_later, B.later_lt_b])
    B.earlierRadius_pos B.earlierOuterRadius_le_one
    (by linarith [B.earlier_lt_buffer]) (by linarith [B.a_lt_earlier]) B.earlierRadius_lt
    (by linarith [B.buffers_separated]) B.buffer_lt_later B.later_lt_b le_rfl B.laterRadius_lt
    B.source B.laterChart B.earlierChart B.earlierCenter B.earlierBall B.laterCenter B.laterBall
    L A hcover B.compactClosure
  exact hb

end RicciFlow.Analysis.Heat.Evolving.KernelObservationBox

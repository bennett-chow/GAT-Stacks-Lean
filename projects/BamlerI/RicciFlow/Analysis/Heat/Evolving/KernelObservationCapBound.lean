/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelObservationCover
import RicciFlow.Analysis.Heat.Evolving.CoreScalarBound

/-! # Observation bounds uniform over every pole in each whole retained cap -/
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff NNReal Topology
namespace RicciFlow.Analysis.Heat.Evolving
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
attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected

/-- The earlier observation chart gives one bound for every later pole on the
whole cap, including its added region. The source observation core is fixed. -/
theorem KernelObservationBox.eventual_cap_bound
    (B : KernelObservationBox I M a b) (hn : 0 < Module.finrank ℝ E)
    (hg : LocallySmoothOn g (Icc a b))
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (hcover : ∀ Q : Set M, IsCompact Q → ∃ n, ∀ i ≥ n, Q ⊆ interior (L i)) :
    ∃ D : ℝ≥0, ∀ᶠ i in atTop, ∃ hS : B.source ≤ (A i).source,
      ∀ T ∈ Icc B.later b, ∀ x : (A i).N,
        ∀ τ ∈ Icc (-B.earlier) (-a), ∀ z ∈ closedBall B.earlierCenter B.earlierRadius,
          |(A i).kernel x T ((A i).core
            ⟨((extChartAt I B.earlierChart).symm ((toEuclidean (E := E)).symm z)).val,
              hS ((extChartAt I B.earlierChart).symm
                ((toEuclidean (E := E)).symm z)).property⟩).val (-τ)| ≤ D := by
  have hab : a < b := B.a_lt_earlier.trans
    (B.earlier_lt_buffer.trans (B.buffers_separated.trans (B.buffer_lt_later.trans B.later_lt_b)))
  obtain ⟨D, hD⟩ := exists_uniform_earlier_core_chart_bound
    (c := -B.earlierBuffer) (c₁ := -B.earlier) (d := -a)
    g hn hab hg (by simp)
    (by linarith [B.buffers_separated, B.buffer_lt_later, B.later_lt_b])
    (B.earlierRadius_pos.trans B.earlierRadius_lt) B.earlierOuterRadius_le_one
    (by linarith [B.earlier_lt_buffer]) (by linarith [B.a_lt_earlier]) B.earlierRadius_lt
    B.source B.earlierChart B.earlierCenter B.earlierBall
  obtain ⟨n, hn⟩ := eventually_restrict_closed_kernel_cores L A hcover B.source B.compactClosure
  refine ⟨D, ?_⟩
  filter_upwards [eventually_ge_atTop n] with i hi
  obtain ⟨hS, Y, _, _, Φ, hΦ, _, hmetric, _⟩ := hn i hi
  refine ⟨hS, ?_⟩
  intro T hT x τ hτ z hz
  have hh := hD F H' J (A i).N (A i).metric (A i).kernel (A i).locallySmooth
    (A i).isKernel Y Φ (fun t _ => hmetric t) T
    (by linarith [B.buffers_separated, B.buffer_lt_later, hT.1]) hT.2 x τ hτ z hz
  simpa only [hΦ] using hh

end RicciFlow.Analysis.Heat.Evolving

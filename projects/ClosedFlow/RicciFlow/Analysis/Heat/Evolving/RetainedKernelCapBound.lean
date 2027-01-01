/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelObservationCapBound

/-! # Uniform whole-cap later-pole bounds at each fixed original earlier pole -/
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
  {g : ℝ → SmoothRiemannianMetric I M} {a b C s t : ℝ}
attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected

/-- For each fixed original earlier pole and positive-gap later time, all late
caps have one supremum bound over every later spatial pole, including the added
region. The original earlier pole is eventually in the same retained core. -/
theorem exists_eventual_uniform_whole_cap_kernel_bound
    (hn : 0 < Module.finrank ℝ E) (hg : LocallySmoothOn g (Icc a b))
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (hcover : ∀ Q : Set M, IsCompact Q → ∃ n, ∀ i ≥ n, Q ⊆ interior (L i))
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (y : M) :
    ∃ D : ℝ≥0, ∀ᶠ i in atTop, ∃ hy : y ∈ (A i).source,
      ∀ x : (A i).N, |(A i).kernel x t ((A i).core ⟨y, hy⟩).val s| ≤ D := by
  have hq : ((t, y), (s, y)) ∈ kernelDomain M a b := ⟨has, hst, htb⟩
  obtain ⟨B, hB⟩ := exists_kernel_observation_neighborhood (I := I) ((t, y), (s, y)) hq
  obtain ⟨w, hw, he⟩ := mem_of_mem_nhdsWithin hq hB
  have ht : w.1.1 = t := congrArg (fun q : (ℝ × M) × (ℝ × M) => q.1.1) he
  have hs : -w.2.1 = s := congrArg (fun q : (ℝ × M) × (ℝ × M) => q.2.1) he
  have hy : ((extChartAt I B.earlierChart).symm
      ((toEuclidean (E := E)).symm w.2.2)).val = y :=
    congrArg (fun q : (ℝ × M) × (ℝ × M) => q.2.2) he
  obtain ⟨D, hD⟩ := B.eventual_cap_bound hn hg L A hcover
  refine ⟨D, ?_⟩
  filter_upwards [hD] with i hi
  obtain ⟨hS, hi⟩ := hi
  have hpoint : y ∈ (A i).source := hy ▸ hS
    ((extChartAt I B.earlierChart).symm ((toEuclidean (E := E)).symm w.2.2)).property
  refine ⟨hpoint, fun x => ?_⟩
  have hh := hi w.1.1 hw.1.1 x w.2.1 hw.2.1 w.2.2 hw.2.2
  rw [ht, hs] at hh
  have hp : (⟨((extChartAt I B.earlierChart).symm
      ((toEuclidean (E := E)).symm w.2.2)).val,
        hS ((extChartAt I B.earlierChart).symm
          ((toEuclidean (E := E)).symm w.2.2)).property⟩ : (A i).source) = ⟨y, hpoint⟩ :=
    Subtype.ext hy
  simpa only [hp] using hh

end RicciFlow.Analysis.Heat.Evolving

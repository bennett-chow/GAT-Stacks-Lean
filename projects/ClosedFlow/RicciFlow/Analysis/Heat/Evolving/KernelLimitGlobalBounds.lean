/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelObservationCapBound

/-! # The whole-cap bound controls the actual original limiting kernel -/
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

omit [I.Boundaryless] [J.Boundaryless] [SigmaCompactSpace M] in
/-- A bound on every later cap pole gives the same bound on the actual original
zero extension, including points outside the retained core. -/
theorem ClosedKernelCore.pullbackKernel_later_bound_of_whole_cap
    {L : Set M} (A : ClosedKernelCore.{u} J g a b L C) {y : M}
    (hy : y ∈ A.source) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ x : A.N, |A.kernel x t (A.core ⟨y, hy⟩).val s| ≤ D) :
    ∀ x : M, |A.pullbackKernel x t y s| ≤ D := by
  intro x
  by_cases hx : x ∈ A.source
  · change |A.pullbackKernel (⟨x, hx⟩ : A.source).val t
      (⟨y, hy⟩ : A.source).val s| ≤ D
    rw [A.pullbackKernel_eq]
    exact hb _
  · simpa only [ClosedKernelCore.pullbackKernel, dite_eq_right hx, abs_zero] using hD

omit [I.Boundaryless] [J.Boundaryless] [SigmaCompactSpace M] in
/-- The same whole-cap bound passes to every original spatial point of the
actual pointwise limit. It also bounds all late original zero extensions. -/
theorem kernel_limit_later_bound_of_whole_caps
    (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (K : KernelFunction M) (y : M) (D : ℝ≥0)
    (hD : ∀ᶠ i in atTop, ∃ hy : y ∈ (A i).source,
      ∀ x : (A i).N, |(A i).kernel x t ((A i).core ⟨y, hy⟩).val s| ≤ D)
    (hlim : ∀ x, Tendsto (fun i => (A i).pullbackKernel x t y s) atTop (𝓝 (K x t y s))) :
    (∀ x, |K x t y s| ≤ D) ∧
      ∀ᶠ i in atTop, ∀ x, |(A i).pullbackKernel x t y s| ≤ D := by
  have he : ∀ᶠ i in atTop, ∀ x, |(A i).pullbackKernel x t y s| ≤ D := by
    filter_upwards [hD] with i hi
    obtain ⟨hy, hb⟩ := hi
    exact (A i).pullbackKernel_later_bound_of_whole_cap hy D.coe_nonneg hb
  refine ⟨fun x => le_of_tendsto (hlim x).abs ?_, he⟩
  filter_upwards [he] with i hi
  exact hi x

end RicciFlow.Analysis.Heat.Evolving

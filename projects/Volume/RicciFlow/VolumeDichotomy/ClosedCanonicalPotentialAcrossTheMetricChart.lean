/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedNativeMetricSolitonPotentialAcrossCubicSet
import RicciFlow.VolumeDichotomy.ClosedPersistentConjugateSliceDensities
import Mathlib.Topology.ExtendFrom

/-! # The unique smooth potential on the entire metric chart -/
noncomputable section
open Set Filter Metric DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Laplacian.MetricExtension MeasureTheory
open scoped Manifold Topology ENNReal ContDiff
namespace RicciFlow.VolumeDichotomy
private abbrev V := EuclideanSpace ℝ (Fin 4)
private abbrev I := 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I ∞ M] [T2Space M]

/-- The extension on the entire metric chart depends only on the regular potential.
It agrees with the assigned potential on the regular complement and is uniquely
determined on the chart even among continuous extensions. -/
theorem canonical_smooth_potential_of_soliton_trace_and_cubic_tubes
    (g : SmoothRiemannianMetric I M) (α : M) (τ : ℝ) {O S : Set V}
    (op : IsOpen O) (closed : IsClosed S) (inside : O ⊆ (extChartAt I α).target)
    {C R : ℝ} (hR : 0 < R) (tube : ∀ r, 0 < r → r < R →
      volume (thickening r S) < ⊤ ∧ volume.real (thickening r S) ≤ C * r ^ 3)
    (f : V → ℝ) (smooth : ContDiffOn ℝ ∞ f (O \ S))
    (bound : ∀ K, IsCompact K → K ⊆ O → ∃ B, ∀ y ∈ K \ S, ‖f y‖ ≤ B)
    (eqn : ∀ y ∈ O \ S, laplacian (LeviCivita g) g (f ∘ extChartAt I α)
      ((extChartAt I α).symm y) = 4 / (2 * τ) - metricScalarAt g ((extChartAt I α).symm y)) :
    let F := extendFrom (O \ S) f
    ContDiffOn ℝ ∞ F O ∧ EqOn F f (O \ S) ∧
      ∀ H : V → ℝ, ContinuousOn H O → EqOn H f (O \ S) → EqOn H F O := by
  intro F
  have null : volume S = 0 := closed.closure_eq ▸ closure_null_of_cubic_spatial_tubes hR tube
  have dense : Dense Sᶜ := volume.dense_of_ae (by
    rw [ae_iff]
    simpa using null)
  have within (y : V) (hy : y ∈ O) : y ∈ closure (O \ S) := op.inter_closure ⟨hy,dense y⟩
  have value (U : Set V) (u : V → ℝ) (openU : IsOpen U)
      (cont : ContinuousOn u U) (equal : EqOn f u (U \ S)) {y : V}
      (hy : y ∈ U) (hyO : y ∈ O) : F y = u y := by
    apply extendFrom_eq (within y hyO)
    apply ((cont.continuousAt (openU.mem_nhds hy)).continuousWithinAt.tendsto).congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (openU.mem_nhds hy)]
      with z hz hu
    exact (equal ⟨hu,hz.2⟩).symm
  refine ⟨?_,extendFrom_extends smooth.continuousOn,?_⟩
  · intro x hx
    obtain ⟨U,u,openU,hxU,sub,sm,agree⟩ :=
      exists_smooth_native_potential_of_soliton_trace_and_cubic_tubes g α τ op closed inside hR
        tube f smooth bound eqn x hx
    have equiv : EqOn F u U := fun _ hy => value U u openU sm.continuousOn agree hy (sub hy)
    exact ((sm.congr equiv).contDiffAt (openU.mem_nhds hxU)).contDiffWithinAt
  · intro H cont eq y hy
    exact (value O H op cont eq.symm hy hy).symm

end RicciFlow.VolumeDichotomy

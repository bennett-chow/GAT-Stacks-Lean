/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.AncientPoleLimit
import RicciFlow.VolumeDichotomy.ClosedCanonicalSource
import RicciFlow.Bamler.MetricFlow.SuperRicciFlowCompactnessUnconditional

/-! # Ancient pointed compactness for actual closed Ricci flows -/

noncomputable section
open Set Filter Bamler Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  [ConnectedSpace N]

private theorem closedPoleGreatest (n : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    IsGreatest (closedPoleSlab n h hh).carrier h := by
  exact isGreatest_Icc (by have := Nat.cast_nonneg (α := ℝ) n; linarith)

section Compact
variable [CompactSpace N] [NeZero (Module.finrank ℝ E)]

/-- The native point-kernel pair, on the support of its distinguished heat
kernel, with the specified source center and exact pole time. -/
def closedPoleHeatPair {h : ℝ} (hh : 0 ≤ h) (n : ℕ) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : IsRicciFlowOn g (closedPoleSlab n h hh).carrier) (z : N) :
    MetricFlowPair.{u} (closedPoleSlab n h hh).carrier :=
  superRicciFlowHeatKernelPair ordConnected_Icc
    (metricFamilySmoothOn_of_forall_locallySmooth hg.locallySmooth)
    (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth)
    (hg.isSuperRicciFlowOn.mono interior_subset) (closedPoleGreatest n hh) z

/-- The full ancient interval and the singleton pole follow from the actual
ordinary Ricci equations on the rows. The compact heat-kernel theorem supplies
their kernels. No concentration or limit-convergence hypothesis is imposed. -/
theorem exists_ancientLimit_of_closedRicciFlow_rows {h : ℝ} (hh : 0 ≤ h)
    (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier) (z : ℕ → N) :
    Nonempty (AncientPoleLimit hh (bamlerHn (Module.finrank ℝ E))
      (fun n => closedPoleHeatPair hh n (g n) (hg n) (z n))) := by
  apply exists_ancientPoleLimit_of_closedPoleSlabs
  · exact fun _ => Subset.rfl
  · intro n
    exact (superRicciFlowHeatKernelPair_compactnessBounds_of_locallySmooth
      ordConnected_Icc (hg n).locallySmooth ((hg n).isSuperRicciFlowOn.mono interior_subset)
      (closedPoleGreatest n hh) (z n) (singleton_subset_iff.mpr (closedPoleGreatest n hh).1)
      zero_le_one (fun _ _ => le_rfl)).1

end Compact

/-- Applies to *any* choice of one shifted closed approximation and basepoint
per slab of the singularity source. The identification of a particular diagonal
with the scalar-rescaled shrinker charts is a separate geometric assertion. -/
theorem exists_ancientLimit_of_closedBlowupSource_rows
    (B : ClosedBlowupSource (E := E) (N := N)) {h : ℝ} (hh : 0 ≤ h)
    (W : ∀ n, ClosedPoleSlabTail B n h hh) (i : ℕ → ℕ) (z : ℕ → N) :
    let : CompactSpace N := ⟨B.closed⟩
    let : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
    Nonempty (AncientPoleLimit hh (bamlerHn (Module.finrank ℝ E))
      (fun n => closedPoleHeatPair hh n ((W n).metric (i n)) ((W n).nativeRicciFlowOn (i n))
        (z n))) := by
  let : CompactSpace N := ⟨B.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
  exact exists_ancientLimit_of_closedRicciFlow_rows hh _ _ z

/-- On the recanonicalized source the new origin is old time minus one and
the spatial metric scale is halved. The same diagonal selection gives an
ancient pointed limit with a genuine strictly positive pole through time zero. -/
theorem exists_ancientLimit_of_recanonicalized_source_rows
    (B : ClosedBlowupSource (E := E) (N := N)) {h : ℝ} (hh : 0 < h) (hsmall : h ≤ 1 / 2)
    (W : ∀ n : ℕ, ClosedPoleSlabTail B (2 * n + 1) 1 zero_le_one)
    (i : ℕ → ℕ) (z : ℕ → N) :
    let : CompactSpace N := ⟨B.closed⟩
    let : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
    Nonempty (AncientPoleLimit hh.le (bamlerHn (Module.finrank ℝ E))
      (fun n => closedPoleHeatPair hh.le n ((W n).recanonicalMetric (i n))
        ((W n).recanonicalNativeRicciFlowOn (i n) hsmall) (z n))) := by
  let : CompactSpace N := ⟨B.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
  exact exists_ancientLimit_of_closedRicciFlow_rows hh.le _ _ z

end RicciFlow.VolumeDichotomy

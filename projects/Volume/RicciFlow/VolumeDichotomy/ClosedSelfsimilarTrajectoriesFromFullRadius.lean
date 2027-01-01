/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedNormalizedActionFromTheActualCutoffAndHeatProofs
import RicciFlow.VolumeDichotomy.ClosedNativeReferenceFiberOfTheModelDefect
import RicciFlow.VolumeDichotomy.ClosedFrozenNormalizedTrajectoryApplication
import RicciFlow.VolumeDichotomy.ClosedRegularTrajectoryOnFourDimensionalNativeFibers
import RicciFlow.VolumeDichotomy.ClosedStableExactOriginalAtlasNativeProbabilities

/-! # The closed-limit trajectory input of the all-centers volume dichotomy -/

noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy

set_option maxHeartbeats 1800000 in
-- The kernel checks the fixed atlas, its four-dimensional fibers and the original clock
-- across the three constructions.
/-- The complete negative-time trajectory action and regularity at every metric-regular
point use the original two-point heat kernels on one stable atlas of the closed flow. -/
theorem closedSelfsimilarTrajectoryRegularity_of_full_curvature_radius
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N] [ConnectedSpace N] (radius : BamlerCurvatureRadiusStatement E N) :
    ClosedSelfsimilarTrajectoryRegularityStatement E N := by
  intro compact nonzero dim L Q P full terminal future conc complete sep ε W vanish good anchor
  have sel := P.exists_original_stable_exact_probability_atlas dim full terminal (dim.symm ▸ conc)
    radius
  obtain ⟨C⟩ := sel
  let S := P.originalOpenPairs none
  let T := Q.times ∩ Iio (0 : ℝ)
  let b : T := ⟨-1,full.ge (by norm_num),by norm_num⟩
  have kernels (s t : S.times) (st : s < t) (y : S.flow.Slice t) :
      S.flow.kernel s t st.le y (⋃ j : {i // (s : ℝ) ∈ interior (C.charts i).lim.times},
        range ((C.charts j.val).lim.slice ⟨s,interior_subset j.property⟩)) = 1 :=
    (C.masses ⟨s,s.2.1⟩).2 ⟨t,t.2.2⟩ st y
  have whole := P.original_full_mass_atlas_covers_native_slice dim full terminal conc
    radius.toUnitSplitStatic radius.toClosedPastThreeSplitUnitRegularity C.subsequence
    C.strictMono C.charts C.covers kernels
  apply P.original_closed_trajectory_of_frozen_normalized_outputs dim full terminal conc
    radius vanish (.of_forall good) C.subsequence C.strictMono C.charts W C.masses (whole b)
    (P.original_regular_trajectory_consumer_on_four_dimensional_fibers dim full terminal
      conc future radius vanish (.of_forall good) W anchor complete sep C.subsequence C.strictMono
      C.charts C.covers C.exactImage)
    (fun pole => P.original_normalized_soliton_action_from_prescribed_closed_data dim full terminal
      conc future radius vanish (.of_forall good) W anchor pole C.subsequence C.strictMono C.stable
      C.charts C.covers C.exactImage)
  intro hT X metric measurable borel A bad pot
  exact P.original_unit_fiber_for_regular_kernel_coordinates full C.subsequence C.charts A bad pot

end RicciFlow.VolumeDichotomy

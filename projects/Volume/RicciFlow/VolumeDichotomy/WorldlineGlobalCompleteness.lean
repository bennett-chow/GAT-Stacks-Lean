/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineOrdinaryFlow
import RicciFlow.VolumeDichotomy.WorldlineDistanceContinuity
import DifferentialGeometry.Geometry.Metric.CompletenessPullback

/-! # Completeness of the genuine ordinary metrics recovered from global worldlines -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} (F : MetricFlow.{u} I)
  (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- Completeness of the actual full-slice flow-box metric, with its sigma compact
carrier instance supplied from the pinned actual slice topology. -/
def CompleteWorldlineFlowBox (a : ℝ) (n : ℕ) (r : ℝ) : Prop :=
  let A : TopologicalSpace.Opens (SliceManifold F a n) := ⊤
  let := SliceManifold.sigmaCompactSpace_opens hI hIn A
  RiemannianMetricComplete (SliceManifold.flowBoxMetric hI hIn hcompat A r)

/-- Global genuine worldlines identify each full carrier with the actual target
slice by a genuine diffeomorphism. Its actual pullback metric is complete. -/
theorem worldline_full_flowBox_complete_of_global_survival
    {a : ℝ} (ha : a ∈ I) (n : ℕ)
    (hglobal : ∀ z : F.regularPart, I ⊆
      (F.regularPartSpacetime hI hIn hcompat).survivalTimes z)
    (hcomplete : ∀ r ∈ I, CompleteWorldlineSlice F hI hIn r n) :
    ∀ r ∈ I, CompleteWorldlineFlowBox F hI hIn hcompat a n r := by
  intro r hr
  let S := F.regularPartSpacetime hI hIn hcompat
  let A : TopologicalSpace.Opens (SliceManifold F a n) := ⊤
  let := SliceManifold.sigmaCompactSpace_opens hI hIn A
  let := SliceManifold.sigmaCompactSpace (F := F) (t := r) (n := n) hI hIn
  let hru := fun z (_ : z ∈ A) => hglobal (z : F.regularPart) hr
  let φ := SliceManifold.flowBoxMap hI hIn hcompat A r hru
  have hφ := SliceManifold.isLocalDiffeomorph_flowBoxMap hI hIn hcompat A r hru
  have hinj := SliceManifold.injective_flowBoxMap hI hIn hcompat A r hru
  have honto : Function.Surjective φ := by
    intro y
    obtain ⟨z,hz⟩ := SliceManifold.exists_survivalPoint_eq hI hIn hcompat y (hglobal y ha)
    refine ⟨⟨z,by trivial⟩,?_⟩
    apply SliceManifold.ext
    change S.survivalPoint (z : F.regularPart) r = (y : F.regularPart)
    rw [hz,worldline_survivalPoint_compose (hglobal y ha) (hglobal y hr)]
    have hy := S.survivalPoint_time (y : F.regularPart)
    rw [show S.time (y : F.regularPart) = r from y.time_val] at hy
    exact hy
  let e := hφ.diffeomorphOfBijective ⟨hinj,honto⟩
  have hpull : Diffeomorph.pullbackMetricCross (SliceManifold.metric F r n) e =
      SliceManifold.flowBoxMetric hI hIn hcompat A r := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [Diffeomorph.pullbackMetricCross_inner,
      SliceManifold.flowBoxMetric_eq hI hIn hcompat A r hru,localPullMetric_inner]
    rfl
  have hc := riemannianMetricComplete_pullbackMetricCross (hcomplete r hr) e
  rw [hpull] at hc
  exact hc

end RicciFlow.VolumeDichotomy

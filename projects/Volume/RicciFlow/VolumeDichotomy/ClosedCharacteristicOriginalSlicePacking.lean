/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientStarVolume
import RicciFlow.Bamler.Structure.CurvatureRadiusCompactnessSlice

/-! # Native fixed-slice packing in the actual original smooth locus

The enclosing ordinary slice-volume cap is proved from the original closed
presentation, on one common selected smooth locus. The lower ball-volume
floor is a separate pointwise-stage input. Its witnesses need no common
source subsequence. Ball compactness and the final closure both use the
original native slice topology.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry Bamler.SmoothFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The original four-dimensional closed rows supply the finite enclosing
slice volume. Independent pointwise lower floors and actual unscathed tubes
then give a finite cover and compact closure in the native slice subtype.
The whole half ball, rather than merely its center, must lie in the same
selected smooth locus and the fixed parabolic localization. -/
theorem original_finite_cover_and_compact_slice_of_pointwise_volume_floor
    (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hdim : Module.finrank ℝ E = 4) (center : Q.flow.SpaceTime) (t : Iio h)
    (A : ℝ≥0) (positiveWindow : 0 < A) {r β : ℝ}
    (positiveRadius : 0 < r) (positiveVolume : 0 < β) :
    let F := (P.originalOpenPairs none).flow
    let hS := P.original_strict_past_setting full hH
    let reg := regularSpacetime (P := P.originalOpenPairs) hS.ordConnected_times
      (P.originalOpenPairs_nontrivial full) hS.regularPartsCompatible'
    ∀ S : Set F.regularPart, S ⊆ (reg none).slice t →
      (∀ q ∈ S, ENNReal.ofReal β ≤
        (reg none).sliceVolume t ((reg none).sliceBall q (r / 2))) →
      (∀ q ∈ S, ∃ Tm Tp : ℝ, (reg none).IsOpenUnscathed q (2 * r) Tm Tp) →
      (∀ q ∈ S, ∀ z ∈ (reg none).sliceBall q (r / 2),
        z.val ∈ P.originalOpenSmoothLocus full hH ∧
        (Q.flow.restrictSpaceTimeEquiv inter_subset_right z.val).val ∈
          Q.flow.starBall center A) →
      (∃ C : Set F.regularPart, C ⊆ S ∧ C.Finite ∧
        S ⊆ ⋃ q ∈ C, (reg none).sliceBall q r) ∧
      IsCompact (closure (((↑) : (reg none).slice t → F.regularPart) ⁻¹' S)) := by
  intro F hS reg S sameTime lower unscathed inside
  let U : Set F.regularPart := {z | z.val ∈ P.originalOpenSmoothLocus full hH ∧
    (Q.flow.restrictSpaceTimeEquiv inter_subset_right z.val).val ∈ Q.flow.starBall center A}
  have upper := P.original_ancient_all_center_ball_sliceVolume_le full hH hdim center t A
    positiveWindow U (fun z hz _ => hz.1) (fun z hz => hz.2)
  have finite : (reg none).sliceVolume t U ≠ (⊤ : ℝ≥0∞) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top upper
  have compactBalls (q : F.regularPart) (hq : q ∈ S) : IsCompact (closure
      (((↑) : (reg none).slice t → F.regularPart) ⁻¹' (reg none).sliceBall q r)) := by
    obtain ⟨Tm, Tp, tube⟩ := unscathed q hq
    have timeq : (reg none).time q = t := sameTime hq
    exact timeq ▸ tube.1 r (by linarith)
  have contained (q : F.regularPart) (hq : q ∈ S) :
      (reg none).sliceBall q (r / 2) ⊆ U := inside q hq
  have positive : 0 < ENNReal.ofReal β := ENNReal.ofReal_pos.mpr positiveVolume
  exact ⟨(reg none).exists_finite_sliceBall_cover_of_sliceVolume_lower_bound
      positiveRadius positive sameTime finite lower contained,
    (reg none).isCompact_closure_slice_of_sliceVolume_lower_bound
      positiveRadius positive sameTime finite lower contained compactBalls⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

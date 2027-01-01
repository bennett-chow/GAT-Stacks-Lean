/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineDistanceContinuity
import RicciFlow.VolumeDichotomy.WorldlineComposition
import RicciFlow.VolumeDichotomy.WorldlineCompactExtension

/-! # Recentring the actual distance of any two worldlines -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} (F : MetricFlow.{u} I)
  (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
/-- Recentring at a common interior time identifies the actual worldline distance
with the genuine local slice-flow distance. Completeness and connectedness of
that slice therefore give continuity, even if the two original points have
different reference times. -/
theorem worldline_pair_distance_continuousAt {t₀ t₁ s : ℝ} (n : ℕ) [NeZero n]
    (p : SliceManifold F t₀ n) (q : SliceManifold F t₁ n)
    (hs : s ∈ interior I)
    (hp : s ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (p : F.regularPart))
    (hq : s ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (q : F.regularPart))
    [ConnectedSpace (SliceManifold F s n)]
    (hcomplete : CompleteWorldlineSlice F hI hIn s n) :
    let S := F.regularPartSpacetime hI hIn hcompat
    ContinuousAt (fun r => (S.sliceEDist r (S.survivalPoint (p : F.regularPart) r)
      (S.survivalPoint (q : F.regularPart) r)).toReal) s := by
  intro S
  let := SliceManifold.sigmaCompactSpace (F := F) (t := s) (n := n) hI hIn
  obtain ⟨p', hp'⟩ := SliceManifold.exists_survivalPoint_eq hI hIn hcompat p hp
  obtain ⟨q', hq'⟩ := SliceManifold.exists_survivalPoint_eq hI hIn hcompat q hq
  have hcont := worldline_distance_continuousAt_of_complete_slice F hI hIn hcompat
    hs n p' q' hcomplete (riemannianEDistOf_ne_top _ _ _)
  apply hcont.congr_of_eventuallyEq
  have hpn := worldline_survivalTimes_mem_nhdsWithin S (p : F.regularPart) hp
  have hqn := worldline_survivalTimes_mem_nhdsWithin S (q : F.regularPart) hq
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hs)] at hpn hqn
  filter_upwards [hpn,hqn] with r hpr hqr
  rw [hp',hq',worldline_survivalPoint_compose hp hpr,
    worldline_survivalPoint_compose hq hqr]

/-- Continuity throughout any compact common worldline interval follows from
complete connected genuine slices. -/
theorem worldline_pair_distance_continuousOn {t₀ t₁ a b : ℝ} (n : ℕ) [NeZero n]
    (p : SliceManifold F t₀ n) (q : SliceManifold F t₁ n)
    (hwindow : Icc a b ⊆ interior I)
    (hp : Icc a b ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (p : F.regularPart))
    (hq : Icc a b ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (q : F.regularPart))
    (hconnected : ∀ s ∈ Icc a b, ConnectedSpace (SliceManifold F s n))
    (hcomplete : ∀ s ∈ Icc a b, CompleteWorldlineSlice F hI hIn s n) :
    let S := F.regularPartSpacetime hI hIn hcompat
    ContinuousOn (fun r => (S.sliceEDist r (S.survivalPoint (p : F.regularPart) r)
      (S.survivalPoint (q : F.regularPart) r)).toReal) (Icc a b) := by
  intro S s hs
  let := hconnected s hs
  exact (worldline_pair_distance_continuousAt F hI hIn hcompat n p q
    (hwindow hs) (hp hs) (hq hs) (hcomplete s hs)).continuousWithinAt

end RicciFlow.VolumeDichotomy

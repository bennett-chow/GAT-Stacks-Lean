/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicOriginalSlicePacking
import RicciFlow.VolumeDichotomy.ClosedOriginalExtractedSmoothLocusTransport

/-! # Packing on the chosen original subsequence's smooth locus

The enclosing cap is applied to the extracted PRESENTATION. Membership in
its smooth locus is transferred at the fixed actual point, rather than by
normalizing a large equality of correspondence-dependent smooth sets.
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

/-- The target flow and its native spacetime proofs are fixed independently
of the presentation data. This keeps extraction metadata out of target casts. -/
private theorem original_enclosing_cap_on_fixed_target
    (D : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hdim : Module.finrank ℝ E = 4)
    (hI : (Q.restrict (Iio_subset_Iic_self (a := h))).times.OrdConnected)
    (hIn : (Q.restrict (Iio_subset_Iic_self (a := h))).times.Nontrivial)
    (compatible : ∀ a b : (Q.restrict (Iio_subset_Iic_self (a := h))).flow.RegularChart,
      a.toRegularPartChart.Compatible b.toRegularPartChart)
    (center : Q.flow.SpaceTime) (t : Iio h) (A : ℝ≥0) (positiveWindow : 0 < A) :
    let F := (Q.restrict (Iio_subset_Iic_self (a := h))).flow
    let M := F.regularPartSpacetime hI hIn compatible
    ∀ U : Set F.regularPart,
      (∀ z ∈ U, M.time z = t → z.val ∈ D.originalOpenSmoothLocus full hH) →
      (U ⊆ {z | (Q.flow.restrictSpaceTimeEquiv inter_subset_right z.val).val ∈
        Q.flow.starBall center A}) →
      M.sliceVolume t U ≤
        ENNReal.ofReal (closedPastCoarseVolumeConstant * ((4 * A : ℝ≥0) : ℝ) ^ 4) := by
  intro F M U smooth localized
  exact D.original_ancient_all_center_ball_sliceVolume_le full hH hdim center t A positiveWindow
    U smooth localized

/-- The enclosing cap is on the chosen σ smooth locus, with volume measured
in the fixed original native limit spacetime. It is proved on P.subsequence σ
and transported only at each actual tested point. -/
theorem original_selected_all_center_ball_sliceVolume_le
    (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hdim : Module.finrank ℝ E = 4) (σ : ℕ → ℕ) (strict : StrictMono σ)
    (center : Q.flow.SpaceTime) (t : Iio h) (A : ℝ≥0) (positiveWindow : 0 < A) :
    let F := (P.originalOpenPairs none).flow
    let hS := P.original_strict_past_setting full hH
    let reg := regularSpacetime (P := P.originalOpenPairs) hS.ordConnected_times
      (P.originalOpenPairs_nontrivial full) hS.regularPartsCompatible'
    ∀ U : Set F.regularPart,
      (∀ z ∈ U, (reg none).time z = t →
        z.val ∈ P.originalSelectedSmoothLocus full hH σ) →
      (U ⊆ {z | (Q.flow.restrictSpaceTimeEquiv inter_subset_right z.val).val ∈
        Q.flow.starBall center A}) →
      (reg none).sliceVolume t U ≤
        ENNReal.ofReal (closedPastCoarseVolumeConstant * ((4 * A : ℝ≥0) : ℝ) ^ 4) := by
  intro F hS reg U smooth localized
  let D := P.subsequence σ strict.tendsto_atTop
  exact original_enclosing_cap_on_fixed_target D full hH hdim
    (hS.ordConnected_times none) (P.originalOpenPairs_nontrivial full none)
    (hS.regularPartsCompatible' none) center t A positiveWindow U
    (fun z hz atTime => P.originalSelectedSmoothLocus_mem_subsequence full hH σ strict
      z.val (smooth z hz atTime)) localized

/-- The entire half ball belongs to the actual σ-selected smooth locus. The
original unselected smooth locus is never substituted for it. The final
compactness is in the fixed original native limit slice topology. -/
theorem original_selected_finite_cover_and_compact_slice_of_pointwise_volume_floor
    (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hdim : Module.finrank ℝ E = 4) (σ : ℕ → ℕ) (strict : StrictMono σ)
    (center : Q.flow.SpaceTime) (t : Iio h) (A : ℝ≥0) (positiveWindow : 0 < A)
    {r β : ℝ} (positiveRadius : 0 < r) (positiveVolume : 0 < β) :
    let F := (P.originalOpenPairs none).flow
    let hS := P.original_strict_past_setting full hH
    let reg := regularSpacetime (P := P.originalOpenPairs) hS.ordConnected_times
      (P.originalOpenPairs_nontrivial full) hS.regularPartsCompatible'
    ∀ S : Set F.regularPart, S ⊆ (reg none).slice t →
      (∀ q ∈ S, ENNReal.ofReal β ≤
        (reg none).sliceVolume t ((reg none).sliceBall q (r / 2))) →
      (∀ q ∈ S, ∃ Tm Tp : ℝ, (reg none).IsOpenUnscathed q (2 * r) Tm Tp) →
      (∀ q ∈ S, ∀ z ∈ (reg none).sliceBall q (r / 2),
        z.val ∈ P.originalSelectedSmoothLocus full hH σ ∧
        (Q.flow.restrictSpaceTimeEquiv inter_subset_right z.val).val ∈
          Q.flow.starBall center A) →
      (∃ C : Set F.regularPart, C ⊆ S ∧ C.Finite ∧
        S ⊆ ⋃ q ∈ C, (reg none).sliceBall q r) ∧
      IsCompact (closure (((↑) : (reg none).slice t → F.regularPart) ⁻¹' S)) := by
  intro F hS reg S sameTime lower unscathed inside
  let U : Set F.regularPart := {z | z.val ∈ P.originalSelectedSmoothLocus full hH σ ∧
    (Q.flow.restrictSpaceTimeEquiv inter_subset_right z.val).val ∈ Q.flow.starBall center A}
  have upper := P.original_selected_all_center_ball_sliceVolume_le full hH hdim σ strict
    center t A positiveWindow U (fun z hz _ => hz.1) (fun z hz => hz.2)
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

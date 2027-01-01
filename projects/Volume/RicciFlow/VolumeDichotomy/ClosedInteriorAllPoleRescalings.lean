/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRebasedAllPolePresentation
import RicciFlow.VolumeDichotomy.ClosedInteriorCMZPresentation

/-! # The original entropy bound on presentations of each actual CMZ rescaling -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
/-- The normalized past admits a closed presentation with the same lower bound for all its
poles and all ordered pairs of times, at every fixed scale. -/
theorem ClosedNoncollapsedLimitPresentation.normalizedPast_all_poles_presentation
    {h L₀ L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q)
    (hN : P.AllPoleNashLower L) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (b : Q.times) (hb : (b : ℝ) < h) (z : Q.flow.Slice b) (c : ℝ≥0) [NeZero c] :
    ∃ S : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L
      (normalizedPastPair Q b z c), S.AllPoleNashLower L := by
  have hd := (tendsto_natCast_atTop_atTop.comp P.depth_tendsto :
    Tendsto (fun i => (P.depth i : ℝ)) atTop atTop)
  obtain ⟨j,hj⟩ := eventually_atTop.1 (hd.eventually (eventually_gt_atTop (-(b : ℝ))))
  let σ := fun i : ℕ => i+j
  have hσ : StrictMono σ := fun _ _ H => Nat.add_lt_add_right H j
  let P' := P.subsequence σ hσ.tendsto_atTop
  have hmem (i) : (b : ℝ) ∈ (closedPoleSlab (P'.depth i) h hh).carrier := by
    refine ⟨?_,hb.le⟩
    have H := hj (i+j) (Nat.le_add_left j i)
    change -((P.depth (i+j):ℝ)+1) ≤ (b : ℝ)
    change -(b : ℝ) < (P.depth (i+j) : ℝ) at H
    linarith
  obtain ⟨xs,H⟩ := exists_rebasedClosed_convergent_poles P' hH b z hmem
  obtain ⟨C,hC⟩ := H c
  obtain ⟨S, hS, _⟩ := exists_rebased_closed_presentation_with_all_poles P'
    (hσ.tendsto_atTop.eventually hN) hb hmem xs c _ C hC
  exact ⟨S, hS⟩

variable {h L₀ L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q)
  (hN : P.AllPoleNashLower L) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
  (full : Q.times = Iic h) {b : ℝ} (hb : b < h)
  (z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩)
  (T : MetricFlowPair.{u} (Iic (0 : ℝ))) (scale : ℕ → ℝ≥0) [∀ n, NeZero (scale n)] (κ : ℕ → ℕ)

include P hN hH in
/-- One fixed entropy floor gives an ordinary closed presentation of every
member of the actual interior tangent source family, at the prescribed
pole. Extracting a different subsequence of these members does not change
the floor. -/
theorem ClosedNoncollapsedLimitPresentation.interiorTangentSource_all_poles_presentation (n : ℕ) :
    ∃ S : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L
      (interiorTangentSourceFamily Q full hb z T scale κ (some n)), S.AllPoleNashLower L := by
  let c := scale (κ n)
  let B := closedInteriorBasedPole Q full hb z
  have hB : (B : ℝ) < h := by
    simpa only [B, closedInteriorBasedPole, closedLimitInteriorPole, add_zero] using hb
  obtain ⟨S, hS⟩ := P.normalizedPast_all_poles_presentation hN hH B hB z c
  let e := closedInteriorNormalizedPastPairIsometry Q full hb z c
  let e' : AEIsometry (interiorTangentSourceFamily Q full hb z T scale κ (some n))
      (normalizedPastPair Q B z c) :=
    {toAEFlowIsometry := e.toAEFlowIsometry, map_probability := e.map_probability}
  exact ⟨S.of_pair_isometry e'.symm, hS⟩

end RicciFlow.VolumeDichotomy

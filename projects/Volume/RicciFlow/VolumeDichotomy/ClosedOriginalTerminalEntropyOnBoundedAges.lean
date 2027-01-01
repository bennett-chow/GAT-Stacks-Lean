/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalPointNashUniform
import RicciFlow.VolumeDichotomy.ClosedPhysicalRowCover

/-! # Uniform original pointed entropy of the terminal pole throughout a bounded age interval -/
noncomputable section
open Set Filter DifferentialGeometry Bamler Bamler.MetricFlow
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- One floor and one tail work for all positive ages at most A, including arbitrarily
small ages, at the actual terminal pole of the closed source. -/
theorem eventually_terminal_pole_nash_on_bounded_ages (A : ℝ) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ᶠ i in atTop, ∀ s ∈ Ico (h - A) h,
      -Y ≤ pointedNashEntropy (P.metric i) (P.originalKernel i) s h (P.pole i) := by
  let β : ℝ≥0 := ⟨Real.sqrt A,Real.sqrt_nonneg _⟩
  let R := 1 + 2 * β
  have hR : (1 : ℝ≥0) ≤ R := le_add_of_nonneg_right (by positivity)
  have bound : Real.sqrt A ≤ (R : ℝ) / 2 := by
    change (β : ℝ) ≤ ((1 + 2 * β : ℝ≥0) : ℝ) / 2
    push_cast
    linarith
  obtain ⟨Y,pos,floor⟩ := P.eventually_original_terminal_ball_nash_floor hR
  refine ⟨Y,pos,?_⟩
  filter_upwards [floor] with i row s hs
  obtain ⟨base,cost⟩ := row
  have inside := (P.poleRows (some i)).flow.mem_parabolicNeighborhood_self
    (P.terminalRow i) R (R ^ 2) (R ^ 2) (zero_lt_one.trans_le hR) base
  have interval : Real.sqrt (h - s) ∈ Ioc (0 : ℝ) ((R : ℝ) / 2) :=
    ⟨Real.sqrt_pos.mpr (sub_pos.mpr hs.2),
      (Real.sqrt_le_sqrt (by linarith only [hs.1] : h - s ≤ A)).trans bound⟩
  have nash := cost (P.terminalRow i) inside _ interval
  change -Y ≤ pointedNashEntropy (P.metric i) (P.originalKernel i)
    (h - Real.sqrt (h - s) ^ 2) h (P.terminalRow i).point.val at nash
  simpa only [Real.sq_sqrt (sub_nonneg.mpr hs.2.le),sub_sub_cancel,P.terminalRow_original_point]
    using nash

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

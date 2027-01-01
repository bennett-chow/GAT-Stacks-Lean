/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ClosedNoncollapsedPresentation
import RicciFlow.VolumeDichotomy.TangentSourceApproximation

/-! Rebased actual point-kernel pairs on the standard ancient tangent domain.
Only the ambient clocks are normalized. The underlying measures remain the
native original kernels restricted to their actual strict-past supports. -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- The entire normalized past is present in the rescaled ambient domain
of any actual point of an ancient pair. -/
theorem normalizedPastDomain_subset {h : ℝ} (P : MetricFlowPair.{u} (Iic h))
    (b : P.times) (c : ℝ≥0) [NeZero c] :
    Iic (0 : ℝ) ⊆ parabolicTimes (Iic h ∩ Iic (b : ℝ)) c (-((c : ℝ)^2 * b)) := by
  have hb : (b : ℝ) ≤ h := P.subset b.2
  rw [inter_eq_right.mpr (Iic_subset_Iic.mpr hb), parabolicTimes_Iic]
  simp only [add_neg_cancel]
  exact Subset.rfl

/-- The native based pair at an actual original pole, with its ambient past
identified with `(-∞,0]`. Its terminal time need not be an actual pair time. -/
def normalizedPastPair {h : ℝ} (P : MetricFlowPair.{u} (Iic h))
    (b : P.times) (z : P.flow.Slice b) (c : ℝ≥0) [NeZero c] :
    MetricFlowPair.{u} (Iic (0 : ℝ)) :=
  ((P.pointedPast b z).shiftRescale b c).restrict (normalizedPastDomain_subset P b c)

/-- The original physical time of a normalized time, including the actual
pole translation. -/
theorem normalizedPast_old_time (b s : ℝ) (c : ℝ≥0) [NeZero c] :
    (s - (-((c : ℝ)^2 * b))) / (c : ℝ)^2 = b + s / (c : ℝ)^2 := by
  rw [sub_neg_eq_add, add_div, mul_div_cancel_left₀ _ (sq_scale_pos (c := c)).ne']
  exact add_comm _ _

/-- Exact actual-time criterion. Missing old times remain missing; only the
ambient past is normalized, and no whole source interval is invented. -/
theorem normalizedPastPair_mem_times {h s : ℝ} (P : MetricFlowPair.{u} (Iic h))
    (b : P.times) (z : P.flow.Slice b) (c : ℝ≥0) [NeZero c] :
    s ∈ (normalizedPastPair P b z c).times ↔
      b + s / (c : ℝ)^2 ∈ P.times ∧ s < 0 := by
  change s ≤ 0 ∧ ((s - (-((c : ℝ)^2 * b))) / (c : ℝ)^2 ∈ P.times ∧
    (s - (-((c : ℝ)^2 * b))) / (c : ℝ)^2 < (b : ℝ)) ↔ _
  rw [normalizedPast_old_time]
  have he : (b : ℝ) + s / (c : ℝ)^2 < b ↔ s < 0 := by
    constructor
    · intro he
      have hd : s / (c : ℝ)^2 < 0 := by linarith
      simpa only [zero_mul] using (div_lt_iff₀ (sq_scale_pos (c := c))).mp hd
    · intro he
      have hd : s / (c : ℝ)^2 < 0 :=
        (div_lt_iff₀ (sq_scale_pos (c := c))).mpr (by simpa only [zero_mul] using he)
      linarith
  rw [he]
  exact ⟨fun h => h.2, fun h => ⟨h.2.le,h⟩⟩

end RicciFlow.VolumeDichotomy

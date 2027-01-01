/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Order.CappedAntitoneInverse
import RicciFlow.Analysis.Euclidean.RadialEnergy

/-! # The canonical radial function from a capped decreasing inverse -/
set_option autoImplicit false
noncomputable section
open Set Metric MeasureTheory
open scoped NNReal Topology
namespace RicciFlow.Analysis.Rearrangement
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The specified spherical rearrangement candidate from the actual input
radius profile, using the fixed capped supremum inverse convention. -/
def radialCappedInverse (r : ℝ → ℝ) (M : ℝ) (x : E) : ℝ :=
  cappedAntitoneInverse r M ‖x‖

/-- The actual radial candidate is nonnegative and bounded by its cap. -/
theorem radialCappedInverse_mem_Icc (r : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M) (x : E) :
    radialCappedInverse r M x ∈ Icc 0 M :=
  ⟨cappedAntitoneInverse_nonneg r hM ‖x‖, cappedAntitoneInverse_le r hM ‖x‖⟩

/-- Right continuity of the radius profile gives the exact strict superlevel
set as an open Euclidean ball, with the original radius witness. -/
theorem superlevel_radialCappedInverse {r : ℝ → ℝ} {M s : ℝ}
    (hs : s ∈ Ico 0 M) (hr : AntitoneOn r (Icc 0 M))
    (hcont : ContinuousWithinAt r (Ioi s) s) :
    {x : E | s < radialCappedInverse r M x} = ball 0 (r s) := by
  ext x
  simpa only [radialCappedInverse, mem_ofPred_eq, mem_ball, dist_zero_right] using
    cappedAntitoneInverse_gt_iff (ρ := ‖x‖) hs hr hcont

/-- The topological support of this same function lies in the actual closed
ball of the initial distribution radius. -/
theorem tsupport_radialCappedInverse_subset {r : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hr : AntitoneOn r (Icc 0 M)) :
    tsupport (radialCappedInverse (n := n) r M) ⊆ closedBall 0 (r 0) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hn
  have hnorm : r 0 ≤ ‖x‖ := by
    have h : ¬‖x‖ ≤ r 0 := by simpa only [mem_closedBall, dist_zero_right] using hn
    exact (lt_of_not_ge h).le
  exact hx (cappedAntitoneInverse_eq_zero_of_ge hM hr hnorm)

/-- Compactness is obtained from the actual Euclidean support ball. -/
theorem hasCompactSupport_radialCappedInverse {r : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hr : AntitoneOn r (Icc 0 M)) : HasCompactSupport (radialCappedInverse (n := n) r M) :=
  (isCompact_closedBall (0 : E) (r 0)).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_radialCappedInverse_subset hM hr)

/-- A quantitative decrease of the radius profile on the open value interval
gives the actual radial function a global Lipschitz bound, including plateaux. -/
theorem lipschitzWith_radialCappedInverse {r : ℝ → ℝ} {M : ℝ} {c : ℝ≥0}
    (hM : 0 ≤ M) (hc : 0 < c) (hr : AntitoneOn r (Icc 0 M))
    (hgap : ∀ a ∈ Ioo 0 M, ∀ b ∈ Ioo 0 M,
      a < b → (c : ℝ) * (b - a) ≤ r a - r b) :
    LipschitzWith c⁻¹ (radialCappedInverse (n := n) r M) := by
  have he : LipschitzWith (c⁻¹ * 1) (radialCappedInverse (n := n) r M) :=
    (cappedAntitoneInverse_lipschitz_of_Ioo hM hc hr hgap).comp lipschitzWith_one_norm
  simpa only [mul_one] using he

/-- Exact superlevel volume of the canonical radial candidate, with the
actual Euclidean unit-ball volume and positive original radius. -/
theorem volume_superlevel_radialCappedInverse {r : ℝ → ℝ} {M s : ℝ}
    (hs : s ∈ Ico 0 M) (hr : AntitoneOn r (Icc 0 M))
    (hcont : ContinuousWithinAt r (Ioi s) s) (hpos : 0 < r s) :
    volume {x : E | s < radialCappedInverse r M x} =
      ENNReal.ofReal ((r s) ^ n) * volume (ball (0 : E) 1) := by
  rw [superlevel_radialCappedInverse hs hr hcont,
    Measure.addHaar_ball_of_pos volume 0 hpos, finrank_euclideanSpace, Fintype.card_fin]

end RicciFlow.Analysis.Rearrangement

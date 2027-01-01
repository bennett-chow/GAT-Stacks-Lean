/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeAnnulus
import OriginalPartitionEnergySources

/-! # Logarithmic gain for every chart direction -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- With m the maximum on the r-ball, the growth up to K r
is controlled by the excess on the square-root ball. -/
def nativeChartAnnulusContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E → ℝ) (r K m e : ℝ), 0 < r → r < 1 → 1 ≤ K →
    K * r ≤ Real.sqrt r → 0 ≤ e →
    UpperSemicontinuousOn v (Metric.closedBall 0 (Real.sqrt r)) →
    (∀ d : E, ‖d‖ = 1 → ∀ z : ℂ, r < ‖z‖ → ‖z‖ < Real.sqrt r →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), CircleIntegrable (fun w => v (w • d)) z t ∧
        v (z • d) ≤ Real.circleAverage (fun w => v (w • d)) z t) →
    (∀ x, ‖x‖ ≤ r → v x ≤ m) → (∀ x, ‖x‖ ≤ Real.sqrt r → v x ≤ m + e) →
    ∀ x, ‖x‖ ≤ K * r → (v x - m) * (-Real.log r) ≤ 2 * Real.log K * e

/-- Apply the comparison to the unit complex line pointing toward x.
The slope is computed from the radii r and its square root. -/
theorem native_chart_annulus : nativeChartAnnulusContract := by
  intro E _ _ v r K m e hr hr1 hK hR he hv hm hin hout x hx
  have hL : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr hr1)
  have hlK := Real.log_nonneg hK
  rcases le_or_gt ‖x‖ r with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hin x h)) hL.le).trans
      (by positivity)
  have hx0 := hr.trans h
  let z : ℂ := ‖x‖
  have hz : ‖z‖ = ‖x‖ := by simp [z]
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ hx0)
  let d := z⁻¹ • x
  have hd : ‖d‖ = 1 := by
    rw [show d = z⁻¹ • x from rfl, norm_smul, norm_inv, hz, inv_mul_cancel₀ hx0.ne']
  have hnorm (w : ℂ) : ‖w • d‖ = ‖w‖ := by rw [norm_smul, hd, mul_one]
  have hsc : UpperSemicontinuousOn (fun w : ℂ => v (w • d))
      (Metric.closedBall 0 (Real.sqrt r)) := by
    refine hv.comp (g := fun w : ℂ => w • d) (by fun_prop) ?_
    intro w hw
    simpa only [Metric.mem_closedBall, dist_zero_right, hnorm] using hw
  let b := 2 * e / -Real.log r
  have hb : 0 ≤ b := div_nonneg (by positivity) hL.le
  have hmul : b * -Real.log r = 2 * e := div_mul_cancel₀ _ hL.ne'
  have hbdy (w : ℂ) (hw : ‖w‖ = r ∨ ‖w‖ = Real.sqrt r) :
      v (w • d) ≤ m - b * Real.log r + b * Real.log ‖w‖ := by
    rcases hw with hw | hw
    · rw [hw, sub_add_cancel]
      exact hin _ (by rw [hnorm, hw])
    · rw [hw, Real.log_sqrt hr.le]
      linarith only [hmul, hout (w • d) (by rw [hnorm, hw])]
  have hrR := Real.lt_sqrt_self_iff.mpr ⟨hr.ne', hr1⟩
  have hc := native_annulus (fun w : ℂ => v (w • d)) r (Real.sqrt r)
    (m - b * Real.log r) b hr hrR hsc (hm d hd) hbdy z (hz.symm ▸ h.le)
      (hz.symm ▸ hx.trans hR)
  rw [show z • d = x from smul_inv_smul₀ hz0 x, hz] at hc
  have hk := Real.log_le_log hx0 hx
  rw [Real.log_mul (zero_lt_one.trans_le hK).ne' hr.ne'] at hk
  have hle : v x - m ≤ b * Real.log K := by
    linarith only [hc, mul_le_mul_of_nonneg_left hk hb]
  exact (mul_le_mul_of_nonneg_right hle hL.le).trans_eq (by
    rw [mul_right_comm, hmul]
    ring)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chart_annulus))

end DifferentialGeometry.PDE.RicciFlow
end

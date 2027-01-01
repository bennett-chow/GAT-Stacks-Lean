/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeBallMean
import OriginalAnnulusSources

/-! # The integral chart deficit at an inner maximizer -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Put the integration ball at an actual maximizer, with fixed
enlargement factor K. The logarithmic excess is uniform in the
dimension and in the volume normalization. -/
def nativeChartDeficitContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (v : E → ℝ) (r K e : ℝ), 0 < r → r < 1 → 1 < K → K * r ≤ Real.sqrt r →
    0 ≤ e → Measurable v → (∃ B : ℝ, ∀ x, ‖x‖ ≤ Real.sqrt r → |v x| ≤ B) →
    UpperSemicontinuousOn v (Metric.closedBall 0 (Real.sqrt r)) →
    (∀ d : E, ‖d‖ = 1 → ∀ z : ℂ, r < ‖z‖ → ‖z‖ < Real.sqrt r →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), CircleIntegrable (fun w => v (w • d)) z t ∧
        v (z • d) ≤ Real.circleAverage (fun w => v (w • d)) z t) →
    (∀ y, ‖y‖ ≤ r → ∀ x ∈ Metric.ball y ((K - 1) * r), v y ≤
      Real.circleAverage (fun z : ℂ => v (y + z • (x - y))) 0 1) →
    (∀ x, ‖x‖ ≤ Real.sqrt r → v x ≤ v 0 + e) →
    ∃ y : E, ‖y‖ ≤ r ∧ (∀ x, ‖x‖ ≤ r → v x ≤ v y) ∧
      let A := v y + 2 * Real.log K * e / (-Real.log r)
      let U := Metric.ball y ((K - 1) * r)
      (∀ x ∈ U, v x ≤ A) ∧
      (∫ x in U, |v x - A| ∂ρ) * (-Real.log r) ≤ ρ.real U * (2 * Real.log K * e)

/-- The larger comparison ball stays inside the square-root chart.
Use the submean at a maximizer of the small ball before estimating
the integral of the nonnegative deficit. -/
theorem native_chart_deficit : nativeChartDeficitContract := by
  intro E _ _ _ _ _ ρ _ v r K e hr hr1 hK hR he hv hb hsc hm hu ho
  obtain ⟨B, hB⟩ := hb
  have hrR := Real.lt_sqrt_self_iff.mpr ⟨hr.ne', hr1⟩
  obtain ⟨y, hy, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn
    (Metric.nonempty_closedBall.mpr hr.le) (isCompact_closedBall 0 r)
    (hsc.mono (Metric.closedBall_subset_closedBall hrR.le))
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  have hmax' : ∀ x, ‖x‖ ≤ r → v x ≤ v y :=
    fun x hx => hmax (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)
  have h0 : v 0 ≤ v y := hmax' 0 (by simpa using hr.le)
  have hgain := native_chart_annulus v r K (v y) e hr hr1 hK.le hR he hsc hm hmax'
    (fun x hx => (ho x hx).trans (add_le_add_left h0 _))
  let U := Metric.ball y ((K - 1) * r)
  have hU (x) (hx : x ∈ U) : ‖x‖ ≤ K * r := by
    have hxy := Metric.mem_ball.mp hx
    rw [dist_eq_norm] at hxy
    linarith only [hy, hxy, norm_sub_norm_le x y]
  have hB' : ∀ x ∈ U, |v x| ≤ B := fun x hx => hB x ((hU x hx).trans hR)
  have hs := native_ball_mean ρ v y ((K - 1) * r) (mul_pos (sub_pos.mpr hK) hr) hv
    ⟨B, hB'⟩ (hu y hy)
  let L := -Real.log r
  have hL : 0 < L := neg_pos.mpr (Real.log_neg hr hr1)
  let A := v y + 2 * Real.log K * e / L
  have hA (x) (hx : x ∈ U) : v x ≤ A :=
    sub_le_iff_le_add'.mp ((le_div_iff₀ hL).mpr (hgain x (hU x hx)))
  refine ⟨y, hy, hmax', hA, ?_⟩
  have hfin : IsFiniteMeasure (ρ.restrict U) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hae : ∀ᵐ x ∂ρ.restrict U, x ∈ U := ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hi := Integrable.of_bound hv.aestronglyMeasurable B
    (hae.mono fun x hx => (Real.norm_eq_abs _).trans_le (hB' x hx))
  have hdef : (∫ x in U, |v x - A| ∂ρ) ≤ ρ.real U * (A - v y) := by
    have hcong : (∫ x in U, |v x - A| ∂ρ) = ∫ x in U, A - v x ∂ρ := by
      refine integral_congr_ae (hae.mono fun x hx => ?_)
      change |v x - A| = A - v x
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hA x hx))]
    rw [hcong, integral_sub (integrable_const _) hi, setIntegral_const, smul_eq_mul, mul_sub]
    exact sub_le_sub_left hs _
  refine (mul_le_mul_of_nonneg_right hdef hL.le).trans_eq ?_
  rw [mul_assoc, show A - v y = 2 * Real.log K * e / L by unfold A; ring,
    div_mul_cancel₀ _ hL.ne']

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_chart_deficit))

end DifferentialGeometry.PDE.RicciFlow
end

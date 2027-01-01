/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scalar variance on an interval does not determine a marked value -/

open Filter Set MeasureTheory
open scoped Topology Interval

namespace RicciFlow.MarkedPointVariance

/-- A triangle of height one, supported on `[0,1/k]` when restricted to the unit interval. -/
def tent (k x : ℝ) : ℝ := max (1 - k*x) 0

/-- The mark at zero retains height one at every scale. -/
@[simp] theorem tent_at_mark (k : ℝ) : tent k 0 = 1 := by simp [tent]

private theorem tent_continuous (k : ℝ) : Continuous (tent k) := by unfold tent; fun_prop

/-- Every positive integer moment of the actual piecewise-linear tent on the unit interval. -/
theorem tent_moment (k : ℝ) (hk : 1 ≤ k) (m : ℕ) :
    (∫ x in (0 : ℝ)..1, tent k x ^ (m+1)) = 1 / (k * (m+2)) := by
  have hk0 : 0 < k := by linarith
  let a : ℝ := 1/k
  have ha : 0 ≤ a := (one_div_pos.mpr hk0).le
  have ha1 : a ≤ 1 := (div_le_iff₀ hk0).mpr (by simpa using hk)
  have hka : k*a = 1 := by dsimp only [a]; field_simp
  let g := fun x => tent k x ^ (m+1)
  let p := fun x : ℝ => (1-k*x) ^ (m+1)
  have hg : Continuous g := (tent_continuous k).pow _
  have hp : Continuous p := by dsimp only [p]; fun_prop
  have hleft : (∫ x in (0 : ℝ)..a, g x) = ∫ x in (0 : ℝ)..a, p x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ha] at hx
    have hlen : k*x ≤ 1 := (mul_le_mul_of_nonneg_left hx.2 hk0.le).trans hka.le
    simp [g, p, tent, max_eq_left (sub_nonneg.mpr hlen)]
  have hright : (∫ x in a..1, g x) = 0 := by
    calc
      (∫ x in a..1, g x) = ∫ _ in a..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le ha1] at hx
        have hlen : 1 ≤ k*x := hka.ge.trans (mul_le_mul_of_nonneg_left hx.1 hk0.le)
        simp [g, tent, max_eq_right (sub_nonpos.mpr hlen)]
      _ = 0 := by simp
  let F := fun x : ℝ => -((1-k*x)^(m+2)) / (k*(m+2))
  have hF (x : ℝ) : HasDerivAt F (p x) x := by
    have h := (((((hasDerivAt_id x).const_mul k).const_sub 1).pow (m+2)).neg).div_const (k*(m+2))
    convert h using 1
    · rfl
    · simp only [p, id_eq, Nat.cast_add, Nat.cast_ofNat, mul_one, Nat.add_succ_sub_one]
      field_simp [hk0.ne']
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := a)
    (fun x _ => hF x) (hp.intervalIntegrable _ _)
  change (∫ x in (0 : ℝ)..1, g x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 a)
    (hg.intervalIntegrable a 1), hright, add_zero, hleft, hI]
  simp [F, hka, div_eq_mul_inv]
-- End of tent_moment

/-- On the unit interval the integral equals the mean, since its length is one. -/
noncomputable def mean (k : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, tent k x

/-- Mean-square deviation from the tent's own mean. -/
noncomputable def variance (k : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, (tent k x - mean k)^2

/-- The exact first moment and variance for every real slope k at least one. -/
theorem tent_mean_variance (k : ℝ) (hk : 1 ≤ k) :
    mean k = 1/(2*k) ∧ variance k = 1/(3*k) - 1/(4*k^2) := by
  have h1 : mean k = 1/(2*k) := by simpa [mean, mul_comm] using tent_moment k hk 0
  have h2 : (∫ x in (0 : ℝ)..1, tent k x ^ 2) = 1/(3*k) := by
    convert tent_moment k hk 1 using 1
    norm_num
    ring
  refine ⟨h1, ?_⟩
  have hc := tent_continuous k
  have he : variance k = (∫ x in (0 : ℝ)..1, tent k x ^ 2) - (mean k)^2 := by
    unfold variance
    calc
      _ = ∫ x in (0 : ℝ)..1, (tent k x^2 - (2*mean k)*tent k x) + (mean k)^2 := by
        apply intervalIntegral.integral_congr
        intro x _
        ring
      _ = _ := by
        have hq : Continuous (fun x => tent k x^2) := hc.pow 2
        have hlin : Continuous (fun x => (2*mean k)*tent k x) := continuous_const.mul hc
        have hsub : Continuous (fun x => tent k x^2 - (2*mean k)*tent k x) := hq.sub hlin
        rw [intervalIntegral.integral_add (hsub.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_sub
          (hq.intervalIntegrable _ _) (hlin.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        change _ - (2*mean k)*mean k + _ = _
        simp only [sub_zero, one_smul]
        ring
  rw [he,h2,h1]
  ring
-- End of tent_mean_variance

/-- The mean and variance both tend to zero although the value at the mark stays one. -/
theorem tent_average_and_variance_tendsto_zero :
    Tendsto mean atTop (𝓝 0) ∧ Tendsto variance atTop (𝓝 0) ∧ ∀ k, tent k 0 = 1 := by
  have h : Tendsto (fun k : ℝ => k⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hmean : mean =ᶠ[atTop] fun k => (1/2:ℝ)*k⁻¹ := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with k hk
    rw [(tent_mean_variance k hk).1]
    ring
  have hvar : variance =ᶠ[atTop] fun k => (1/3:ℝ)*k⁻¹ - (1/4:ℝ)*(k⁻¹)^2 := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with k hk
    rw [(tent_mean_variance k hk).2]
    ring
  refine ⟨?_, ?_, tent_at_mark⟩
  · rw [tendsto_congr' hmean]
    simpa using h.const_mul (1/2:ℝ)
  · rw [tendsto_congr' hvar]
    simpa using (h.const_mul (1/3:ℝ)).sub ((h.pow 2).const_mul (1/4:ℝ))
-- End of tent_average_and_variance_tendsto_zero

end RicciFlow.MarkedPointVariance

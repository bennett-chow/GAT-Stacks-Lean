/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A sharp quadratic upper cost bound and a first-order test derivative
identify the two-sided speed limit. -/

noncomputable section
open Filter Set
open scoped Topology

namespace RicciFlow.Analysis.Calculus

/-- A test with derivative equal to the energy, together with matching
quadratic cost estimates, forces the normalized distance to its exact speed. -/
theorem tendsto_distance_div_abs_of_quadratic_test
    (D F : ℝ → ℝ) {E C : ℝ} (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hD : ∀ h, 0 ≤ D h) (hF : HasDerivAt F E 0)
    (hupper : ∀ ε > 0, ∀ᶠ h in 𝓝 0, D h ^ 2 ≤ h ^ 2 * (E + ε))
    (htest : ∀ᶠ h in 𝓝 0,
      |F h - F 0| ≤ Real.sqrt E * D h + C * D h ^ 2) :
    Tendsto (fun h => D h / |h|) (𝓝[≠] 0) (𝓝 (Real.sqrt E)) := by
  have hsqrt : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE
  have hsqrt0 : 0 ≤ Real.sqrt E := Real.sqrt_nonneg E
  have hlim : Tendsto (fun h => |F h - F 0| / |h|) (𝓝[≠] 0) (𝓝 E) := by
    simpa only [slope, vsub_eq_sub, sub_zero, smul_eq_mul, abs_mul, abs_inv,
      abs_of_nonneg hE, div_eq_mul_inv, mul_comm] using hF.tendsto_slope.abs
  have hzero : Tendsto (fun h : ℝ => |h|) (𝓝[≠] 0) (𝓝 0) := by
    have hh : Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [abs_zero] using hh.abs
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases hz : E = 0
    · have ha0 : a < 0 := by simpa only [hz, Real.sqrt_zero] using ha
      exact Eventually.of_forall (fun h => ha0.trans_le (div_nonneg (hD h) (abs_nonneg h)))
    have hp : 0 < Real.sqrt E := Real.sqrt_pos.mpr (lt_of_le_of_ne hE (Ne.symm hz))
    have halim : Real.sqrt E * a < E := by nlinarith
    have hlim' : Tendsto (fun h => |F h - F 0| / |h| - C * (E + 1) * |h|)
        (𝓝[≠] 0) (𝓝 E) := by
      simpa only [mul_zero, sub_zero] using hlim.sub (hzero.const_mul (C * (E + 1)))
    filter_upwards [hlim'.eventually_const_lt halim,
      (hupper 1 (by norm_num)).filter_mono nhdsWithin_le_nhds,
      htest.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with h hl hu ht hn
    have hne : h ≠ 0 := hn
    have habs : 0 < |h| := abs_pos.mpr hne
    have hc := mul_le_mul_of_nonneg_left hu hC
    have hb : |F h - F 0| / |h| ≤
        Real.sqrt E * (D h / |h|) + C * (E + 1) * |h| := by
      calc
        _ ≤ (Real.sqrt E * D h + C * (h ^ 2 * (E + 1))) / |h| :=
          div_le_div_of_nonneg_right (ht.trans (add_le_add le_rfl hc)) habs.le
        _ = _ := by
          rw [← sq_abs h]
          field_simp
    apply (mul_lt_mul_iff_of_pos_left hp).mp
    linarith
  · intro b hb
    have hb0 : 0 < b := (Real.sqrt_nonneg E).trans_lt hb
    have heps : 0 < (b ^ 2 - E) / 2 := by nlinarith
    filter_upwards [(hupper ((b ^ 2 - E) / 2) heps).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with h hu hn
    have hne : h ≠ 0 := hn
    have hq : (D h / |h|) ^ 2 ≤ E + (b ^ 2 - E) / 2 := by
      rw [div_pow, sq_abs]
      exact (div_le_iff₀ (sq_pos_of_ne_zero hne)).mpr (by nlinarith [hu])
    nlinarith

end RicciFlow.Analysis.Calculus

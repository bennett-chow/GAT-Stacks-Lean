/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! # Interior control of a monotone function from its integrated deviation -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory

namespace RicciFlow.Analysis.Calculus

/-- An integrated absolute-deviation bound controls both sides of a
nonincreasing function at an interior point. Each side uses its own
distance to the outer endpoint. No derivative hypothesis is needed. -/
theorem antitoneOn_bounds_of_integral_abs_le
    {F : ℝ → ℝ} {a b t c B : ℝ}
    (hF : AntitoneOn F (Icc a b)) (hFc : ContinuousOn F (Icc a b))
    (hat : a < t) (htb : t < b)
    (hB : (∫ s in a..b, |F s - c|) ≤ B) :
    c - B / (b - t) ≤ F t ∧ F t ≤ c + B / (t - a) := by
  let f := fun s => |F s - c|
  have hfc : ContinuousOn f (Icc a b) := (hFc.sub continuousOn_const).abs
  have hfi := hfc.intervalIntegrable_of_Icc (μ := volume) (hat.trans htb).le
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc a b)] f :=
    Filter.Eventually.of_forall (fun _ => abs_nonneg _)
  have ht : t ∈ Icc a b := ⟨hat.le, htb.le⟩
  have hleft : (∫ s in a..t, f s) ≤ B :=
    (intervalIntegral.integral_mono_interval le_rfl hat.le htb.le hpos hfi).trans hB
  have hright : (∫ s in t..b, f s) ≤ B :=
    (intervalIntegral.integral_mono_interval hat.le htb.le le_rfl hpos hfi).trans hB
  constructor
  · have hi := intervalIntegral.integral_mono_on (μ := volume) htb.le
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => c - F t) volume t b)
      ((hfc.mono (Icc_subset_Icc hat.le le_rfl)).intervalIntegrable_of_Icc htb.le)
      (fun s hs => calc
        c - F t ≤ c - F s := sub_le_sub_left (hF ht ⟨hat.le.trans hs.1, hs.2⟩ hs.1) c
        _ ≤ |F s - c| := by simpa only [neg_sub] using neg_le_abs (F s - c))
    rw [intervalIntegral.integral_const] at hi
    simp only [smul_eq_mul] at hi
    have hh : c - F t ≤ B / (b - t) := (le_div_iff₀ (sub_pos.mpr htb)).mpr
      (by nlinarith only [hi, hright])
    linarith only [hh]
  · have hi := intervalIntegral.integral_mono_on (μ := volume) hat.le
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => F t - c) volume a t)
      ((hfc.mono (Icc_subset_Icc le_rfl htb.le)).intervalIntegrable_of_Icc hat.le)
      (fun s hs => calc
        F t - c ≤ F s - c := sub_le_sub_right (hF ⟨hs.1, hs.2.trans htb.le⟩ ht hs.2) c
        _ ≤ |F s - c| := le_abs_self _)
    rw [intervalIntegral.integral_const] at hi
    simp only [smul_eq_mul] at hi
    have hh : F t - c ≤ B / (t - a) := (le_div_iff₀ (sub_pos.mpr hat)).mpr
      (by nlinarith only [hi, hleft])
    linarith only [hh]

end RicciFlow.Analysis.Calculus

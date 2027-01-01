/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Exact logarithmic two-scale integration
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set
namespace RicciFlow.Analysis.Calculus
/-- Integrating a rational scalar barrier gives the exact two-scale logarithmic
loss, including zero barrier and coincident positive scales. -/
theorem logarithmic_two_scale_lower
    {f f' : ℝ → ℝ} {n c a b : ℝ} (hn : 0 < n) (ha : 0 < a) (hab : a ≤ b)
    (hden : ∀ t ∈ Icc a b, 0 < 1 - (2 * c / n) * (b - t))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hlower : ∀ t ∈ Icc a b, c / (1 - (2 * c / n) * (b - t)) - n / (2 * t) ≤ f' t) :
    0 < b / a * (1 - (2 * c / n) * (b - a)) ∧
    f a - n / 2 * Real.log (b / a * (1 - (2 * c / n) * (b - a))) ≤ f b := by
  let d : ℝ → ℝ := fun t => 1 - (2 * c / n) * (b - t)
  let P : ℝ → ℝ := fun t => n / 2 * (Real.log (d t) - Real.log t)
  have hb : 0 < b := ha.trans_le hab
  have hP (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt P (c / d t - n / (2 * t)) t := by
    have htpos : 0 < t := ha.trans_le ht.1
    have hd' : HasDerivAt d (2 * c / n) t := by
      convert (hasDerivAt_const t (1:ℝ)).sub
        (((hasDerivAt_const t b).sub (hasDerivAt_id t)).const_mul (2 * c / n)) using 1 <;>
        first | rfl | ring
    have hh := ((hd'.log (hden t ht).ne').sub
      (Real.hasDerivAt_log htpos.ne')).const_mul (n / 2)
    convert hh using 1
    field_simp
  have hc : ContinuousOn (fun t => f t - P t) (Icc a b) :=
    fun t ht => (hd t ht).continuousWithinAt.sub (hP t ht).continuousAt.continuousWithinAt
  have hm : MonotoneOn (fun t => f t - P t) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc
      (f' := fun t => f' t - (c / d t - n / (2 * t)))
    · intro t ht
      exact ((hd t (interior_subset ht)).sub (hP t (interior_subset ht)).hasDerivWithinAt).mono
        interior_subset
    · intro t ht
      exact sub_nonneg.mpr (hlower t (interior_subset ht))
  have hh := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hda : 0 < d a := hden a (left_mem_Icc.mpr hab)
  refine ⟨mul_pos (div_pos hb ha) hda, ?_⟩
  have hlog : Real.log (b / a * d a) = Real.log b - Real.log a + Real.log (d a) := by
    rw [Real.log_mul (div_ne_zero hb.ne' ha.ne') hda.ne',Real.log_div hb.ne' ha.ne']
  change f a - n / 2 * Real.log (b / a * d a) ≤ f b
  rw [hlog]
  have hdb : d b = 1 := by simp [d]
  simp only [P,hdb,Real.log_one,zero_sub] at hh
  linarith
end RicciFlow.Analysis.Calculus

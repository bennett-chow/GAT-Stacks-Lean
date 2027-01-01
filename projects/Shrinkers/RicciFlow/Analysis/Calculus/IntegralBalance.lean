/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Absolute continuity and differentiation from integral balances -/

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.Analysis

/-- An exact integral balance with an integrable flux gives absolute
continuity and the corresponding derivative almost everywhere in the interior. -/
theorem absolutelyContinuous_and_ae_hasDerivAt_of_integral_balance
    {E F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : IntervalIntegrable F volume a b)
    (hbalance : ∀ t ∈ Icc a b, E t - E a = ∫ s in a..t, F s) :
    AbsolutelyContinuousOnInterval E a b ∧
      ∀ᵐ t, t ∈ Ioo a b → HasDerivAt E (F t) t := by
  have hac := hF.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => E a) a b :=
    (LipschitzWith.const (E a)).lipschitzOnWith.absolutelyContinuousOnInterval
  have heq : EqOn (fun t => E a + ∫ s in a..t, F s) E (Icc a b) := by
    intro t ht
    linarith only [hbalance t ht]
  refine ⟨(hc.fun_add hac).congr (by simpa only [uIcc_of_le hab] using heq), ?_⟩
  filter_upwards [hF.ae_hasDerivAt_integral] with t ht htm
  have hdt := (ht (by rw [uIcc_of_le hab]; exact ⟨htm.1.le, htm.2.le⟩)
    a left_mem_uIcc).const_add (E a)
  apply hdt.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds htm.1 htm.2] with s hs
  exact (heq ⟨hs.1.le, hs.2.le⟩).symm
/-- Local integral balances imply the actual derivative identity almost
everywhere on the whole domain. No common collar or global integrability
assumption is needed. -/
theorem ae_hasDerivAt_of_locally_integral_balance
    {E F : ℝ → ℝ} {U : Set ℝ}
    (hlocal : ∀ x ∈ U, ∃ a b, a < x ∧ x < b ∧
      IntervalIntegrable F volume a b ∧
      ∀ t ∈ Icc a b, E t - E a = ∫ s in a..t, F s) :
    ∀ᵐ x, x ∈ U → HasDerivAt E (F x) x := by
  classical
  apply ae_iff.mpr
  apply measure_null_of_locally_null
  intro x hx
  have hxU : x ∈ U := by by_contra hn; exact hx (fun h => (hn h).elim)
  obtain ⟨a, b, hax, hxb, hi, he⟩ := hlocal x hxU
  have hd := (absolutelyContinuous_and_ae_hasDerivAt_of_integral_balance
    (hax.trans hxb).le hi he).2
  refine ⟨{y | ¬(y ∈ U → HasDerivAt E (F y) y)} ∩ Ioo a b,
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hax hxb)), ?_⟩
  apply measure_mono_null _ (ae_iff.mp hd)
  intro y hy hdy
  exact hy.1 (fun _ => hdy hy.2)
end RicciFlow.Analysis

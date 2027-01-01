/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.CompactProductSetIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

/-! # Integrating a uniform bound on an original closed time rectangle -/
noncomputable section
open Set MeasureTheory
namespace RicciFlow.Analysis.Integration.Measure

/-- A continuous field bounded on a closed rectangle has its iterated integral
bounded by the rectangle area times that same bound. All integrability is
obtained from the original compact rectangle. -/
theorem double_intervalIntegral_le_const
    {F : ℝ → ℝ → ℝ} {a b c d L : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc c d))
    (hbound : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, F x y ≤ L) :
    (∫ x in a..b, ∫ y in c..d, F x y) ≤ (b - a) * (d - c) * L := by
  have hc : ContinuousOn (fun x => ∫ y in c..d, F x y) (Icc a b) := by
    have hh := continuousOn_setIntegral_of_compact_product isCompact_Icc isCompact_Icc
      measurableSet_Icc (Subset.refl _) hF (μ := volume)
    apply hh.congr
    intro x _
    dsimp only
    rw [intervalIntegral.integral_of_le hcd, integral_Icc_eq_integral_Ioc]
  have hb (x : ℝ) (hx : x ∈ Icc a b) : (∫ y in c..d, F x y) ≤ (d - c) * L := by
    have hf : ContinuousOn (F x) (Icc c d) :=
      hF.comp (f := fun y => (x, y)) (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy => ⟨hx, hy⟩)
    have hi := hf.intervalIntegrable_of_Icc hcd (μ := volume)
    have hh := intervalIntegral.integral_mono_on hcd hi (intervalIntegrable_const)
      (hbound x hx)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hh
  have hh := intervalIntegral.integral_mono_on hab (hc.intervalIntegrable_of_Icc hab (μ := volume))
    intervalIntegrable_const hb
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_assoc] using hh

end RicciFlow.Analysis.Integration.Measure

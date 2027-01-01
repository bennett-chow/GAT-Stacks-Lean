/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Information.EntropyPower
/-!
# Compact logarithmic Jensen inequality

Actual probability integrals, and an algebraic sharp limit of all finite
power costs. No Taylor remainder or unproved limiting law is assumed.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MeasureTheory
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
/-- Jensen's logarithmic inequality for actual compact probability integrals. -/
theorem integral_log_le_log_integral_of_positive
    (f : X → ℝ) (hf : Continuous f) (hpos : ∀ x, 0 < f x) :
    (∫ x, Real.log (f x) ∂μ) ≤ Real.log (∫ x, f x ∂μ) := by
  let Z := ∫ x, f x ∂μ
  have hi := hf.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hl := (hf.log (fun x => (hpos x).ne')).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hZ : 0 < Z := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (hpos x).le) hi).mpr
    have hs : Function.support f = univ := by
      ext x
      simp only [Function.mem_support,ne_eq,(hpos x).ne',not_false_eq_true,mem_univ]
    simp only [hs,measure_univ,zero_lt_one]
  have hb := integral_mono (hl.sub (integrable_const (Real.log Z)))
    ((hi.div_const Z).sub (integrable_const 1)) (fun x => by
      have h := Real.log_le_sub_one_of_pos (div_pos (hpos x) hZ)
      rwa [Real.log_div (hpos x).ne' hZ.ne'] at h)
  simp only [Pi.sub_apply] at hb
  rw [integral_sub hl (integrable_const (Real.log Z)),
    integral_sub (hi.div_const Z) (integrable_const 1),integral_div] at hb
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hb
  change (∫ x, Real.log (f x) ∂μ)-Real.log Z ≤ Z/Z-1 at hb
  rw [div_self hZ.ne'] at hb
  linarith
end MeasureTheory
namespace Real
/-- Removing all finite power costs gives the sharp limiting cost. -/
theorem le_add_of_forall_power_cost {A B C : ℝ} (hC : 0 ≤ C)
    (h : ∀ p : ℝ, 1 < p → A ≤ B + p * C/(p-1)) : A ≤ B+C := by
  by_contra hnot
  have hd : 0 < A-B-C := by linarith
  let p := 1+(C+1)/(A-B-C)
  have hp : 1 < p := by
    dsimp [p]
    exact lt_add_of_pos_right 1 (div_pos (by linarith) hd)
  have hh : (A-B) * (p-1) ≤ p * C :=
    (le_div_iff₀ (sub_pos.mpr hp)).mp (by linarith [h p hp])
  have he : (A-B-C) * (p-1) = C+1 := by
    dsimp [p]
    field_simp
    ring
  nlinarith
end Real

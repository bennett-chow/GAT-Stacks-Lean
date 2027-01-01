/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.CompactSpatialDerivatives
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Continuity and initial differentiation of actual triangular integrals

Only joint continuity on the closed time triangle is required. Rescaling the
actual integral to a fixed unit interval proves continuity and the genuine
initial one-sided derivative, without differentiating the input family.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace RicciFlow.Analysis.Integration
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace
private instance : IsFiniteMeasure (volume : Measure (Icc (0 : ℝ) 1)) where
  measure_univ_lt_top := by
    rw [MeasureTheory.Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top

omit [CompleteSpace F] in
/-- The actual oriented integral equals its affine unit-interval rescaling,
including coinciding and reversed endpoints. -/
theorem intervalIntegral_eq_unit_average (f : ℝ → F) (a b : ℝ) :
    (∫ t in a..b, f t) =
      (b - a) • ∫ r : Icc (0 : ℝ) 1, f ((b - a) * r.val + a) := by
  rw [integral_subtype measurableSet_Icc (fun r : ℝ => f ((b - a) * r + a)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp

omit [CompleteSpace F] in
/-- Rescaling a continuous triangular integrand gives a continuous unit average
on the original closed interval. -/
theorem continuousOn_triangular_unit_average {a b : ℝ} (H : ℝ → ℝ → F)
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2)
      {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b}) :
    ContinuousOn (fun t => ∫ r : Icc (0 : ℝ) 1, H t ((t - a) * r.val + a)) (Icc a b) := by
  apply continuousOn_integral_of_compact_support isCompact_univ
  · apply hH.comp
      ((continuousOn_fst).prodMk
        (((continuousOn_fst.sub continuousOn_const).mul
          (continuous_subtype_val.comp continuous_snd).continuousOn).add continuousOn_const))
    intro p hp
    have hr := p.2.property
    dsimp only [Function.comp_def, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
    refine ⟨?_, ?_, hp.1.2⟩ <;> nlinarith [hp.1.1, hr.1, hr.2]
  · intro _ r _ hr
    exact (hr (mem_univ r)).elim

omit [CompleteSpace F] in
/-- The actual triangular integral is continuous on the closed time interval,
including both endpoints. -/
theorem continuousOn_triangular_integral {a b : ℝ} (H : ℝ → ℝ → F)
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2)
      {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b}) :
    ContinuousOn (fun t => ∫ r in a..t, H t r) (Icc a b) := by
  have hgap : ContinuousOn (fun t : ℝ => t - a) (Icc a b) :=
    continuousOn_id.sub (continuousOn_const (c := a))
  have h := hgap.smul (continuousOn_triangular_unit_average H hH)
  apply h.congr
  intro t _
  exact intervalIntegral_eq_unit_average (H t) a t

/-- The unit average at the initial endpoint is the actual diagonal value. -/
theorem triangular_unit_average_initial (H : ℝ → ℝ → F) (a : ℝ) :
    (∫ r : Icc (0 : ℝ) 1, H a ((a - a) * r.val + a)) = H a a := by
  simp only [sub_self, zero_mul, zero_add, integral_const]
  have hm : (volume : Measure (Icc (0 : ℝ) 1)).real univ = 1 := by
    rw [Measure.real, MeasureTheory.Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    simp
  rw [hm, one_smul]

/-- Joint continuity alone gives the genuine right initial derivative of the
actual triangular integral, with the positive diagonal endpoint term. -/
theorem hasDerivWithinAt_triangular_integral_initial {a b : ℝ} (hab : a < b)
    (H : ℝ → ℝ → F)
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2)
      {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b}) :
    HasDerivWithinAt (fun t => ∫ r in a..t, H t r) (H a a) (Ici a) a := by
  let A (t : ℝ) := ∫ r : Icc (0 : ℝ) 1, H t ((t - a) * r.val + a)
  have hc := continuousOn_triangular_unit_average H hH a ⟨le_rfl, hab.le⟩
  have hA : Tendsto A (𝓝[>] a) (𝓝 (H a a)) := by
    rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE hab,
      triangular_unit_average_initial H a] at hc
    exact hc.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hset : Ici a \ {a} = Ioi a := by ext x; simp
  rw [hset]
  apply hA.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope, intervalIntegral.integral_same, vsub_eq_sub, sub_zero,
    intervalIntegral_eq_unit_average (H t) a t]
  exact (inv_smul_smul₀ (sub_ne_zero.mpr (ne_of_gt ht)) (A t)).symm

end RicciFlow.Analysis.Integration

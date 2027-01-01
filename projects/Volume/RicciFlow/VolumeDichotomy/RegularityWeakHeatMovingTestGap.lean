/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatRetainedCost
import Mathlib.Analysis.Calculus.MeanValue

/-! # Transferring a core gap increment estimate to every moving compact test -/
noncomputable section
open Set MeasureTheory
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- A bounded multiplier that varies by at most H times the gap length costs
one additional length term. The localization of v need only agree with u
on the compact spatial support of the tested multiplier. -/
theorem integral_moving_test_gap_le
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {K : Set X} (hK : IsCompact K)
    {u v φ : ℝ → X → ℝ} {a b P H B : ℝ}
    (ha : Continuous (u a)) (hb : Continuous (u b))
    (hφa : Continuous (φ a)) (hφb : Continuous (φ b))
    (hza : ∀ x ∉ K, φ a x = 0) (hzb : ∀ x ∉ K, φ b x = 0)
    (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hval : ∀ x ∈ K, |u a x| ≤ B) (hφ : ∀ x ∈ K, |φ b x| ≤ P)
    (hvar : ∀ x ∈ K, |φ b x - φ a x| ≤ H * (b - a))
    (hagree : ∀ x ∈ K, u a x = v a x ∧ u b x = v b x)
    (hi : Integrable (fun x => |v b x - v a x|) μ) :
    (∫ x, |u b x*φ b x-u a x*φ a x| ∂μ) ≤
      P*(∫ x, |v b x-v a x| ∂μ) + (B*(H*(b-a)))*μ.real K := by
  classical
  let f := fun x => u b x*φ b x-u a x*φ a x
  have hf : Integrable (fun x => |f x|) μ := by
    apply ((hb.mul hφb).sub (ha.mul hφa)).abs.integrable_of_hasCompactSupport
    exact HasCompactSupport.intro hK (fun x hx => by simp [hza x hx,hzb x hx])
  let C := B*(H*(b-a))
  have hC : Integrable (K.indicator (fun _ => C)) μ :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  calc
    _ ≤ ∫ x, P*|v b x-v a x| + K.indicator (fun _ => C) x ∂μ := by
      apply integral_mono hf ((hi.const_mul P).add hC)
      intro x
      change |u b x * φ b x - u a x * φ a x| ≤ P * |v b x - v a x| + K.indicator (fun _ => C) x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        have he : u b x*φ b x-u a x*φ a x =
            (u b x-u a x)*φ b x+u a x*(φ b x-φ a x) := by ring
        rw [he]
        apply (abs_add_le _ _).trans
        rw [abs_mul,abs_mul, (hagree x hx).1, (hagree x hx).2]
        apply add_le_add
        · simpa only [mul_comm P] using
            mul_le_mul_of_nonneg_left (hφ x hx) (abs_nonneg (v b x-v a x))
        · exact mul_le_mul ((hagree x hx).1 ▸ hval x hx) (hvar x hx) (abs_nonneg _) hB
      · simp only [hza x hx,hzb x hx,mul_zero,sub_self,abs_zero,indicator_of_notMem hx,add_zero]
        exact mul_nonneg hP (abs_nonneg _)
    _ = _ := by
      have hI : Integrable (fun x => P * |v b x - v a x|) μ := hi.const_mul P
      rw [integral_add hI hC,integral_const_mul,integral_indicator hK.measurableSet,
        setIntegral_const]
      simp only [C,smul_eq_mul]
      ring

/-- The multiplier bound used above follows from a genuine bound for the
time derivative on the full closed slab containing the gap. -/
theorem compact_test_time_variation_of_derivative_bound
    {F : ℝ → ℝ} {a b H : ℝ} (hab : a ≤ b)
    (hF : ∀ t ∈ Icc a b, DifferentiableAt ℝ F t)
    (hd : ∀ t ∈ Icc a b, |deriv F t| ≤ H) :
    |F b - F a| ≤ H*(b-a) := by
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := F) (C := H) (fun t ht => (hF t ht).hasDerivAt.hasDerivWithinAt)
    (fun t ht => hd t (Ico_subset_Icc_self ht)) b ⟨hab,le_rfl⟩
  simpa only [Real.norm_eq_abs] using he

end RicciFlow.VolumeDichotomy

/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.LeftRight

/-! Endpoint integrability from logarithmic growth and an exact nonnegative
energy identity. These lemmas address the time-zero endpoint explicitly. -/

noncomputable section
open Set Filter MeasureTheory intervalIntegral
open scoped Topology

namespace RicciFlow.Analysis

/-- Positive-time continuity and logarithmic growth suffice for integration
from zero; no value or continuity assumption at zero is needed. -/
theorem intervalIntegrable_of_log_bound {F : ℝ → ℝ} {T A B : ℝ} (hT : 0 < T)
    (hF : ContinuousOn F (Ioi 0))
    (hbound : ∀ t ∈ Ioc 0 T, |F t| ≤ A + B * |Real.log t|) :
    IntervalIntegrable F volume 0 T := by
  have hlog : IntervalIntegrable (fun t => |Real.log t|) volume 0 T :=
    intervalIntegrable_log'.abs
  have hd : IntervalIntegrable (fun t => A + B * |Real.log t|) volume 0 T :=
    intervalIntegrable_const.add (hlog.const_mul B)
  apply hd.mono_fun'
  · rw [uIoc_of_le hT.le]
    exact (hF.mono (fun _ ht => ht.1)).aestronglyMeasurable measurableSet_Ioc
  · rw [uIoc_of_le hT.le]
    exact ae_restrict_of_forall_mem measurableSet_Ioc
      (fun t ht => by simpa only [Real.norm_eq_abs] using hbound t ht)

/-- Logarithmic growth makes tF(t) continuous at zero with value zero. -/
theorem continuousOn_mul_self_of_log_bound {F : ℝ → ℝ} {T A B : ℝ} (hT : 0 < T)
    (hF : ContinuousOn F (Ioi 0))
    (hbound : ∀ t ∈ Ioc 0 T, |F t| ≤ A + B * |Real.log t|) :
    ContinuousOn (fun t => t * F t) (Icc 0 T) := by
  have hc : Continuous (fun t : ℝ => |t| * A + B * |t * Real.log t|) :=
    (continuous_abs.mul_const A).add (Real.continuous_mul_log.abs.const_mul B)
  have hu : Tendsto (fun t : ℝ => |t| * A + B * |t * Real.log t|) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖t * F t‖ ≤ |t| * A + B * |t * Real.log t| := by
    filter_upwards [self_mem_nhdsWithin,
      (nhdsWithin_le_nhds (Iio_mem_nhds hT))] with t ht htT
    have hb := mul_le_mul_of_nonneg_left (hbound t ⟨ht, htT.le⟩) (abs_nonneg t)
    simpa only [Real.norm_eq_abs, abs_mul, mul_add, mul_assoc, mul_left_comm, mul_comm] using hb
  have hz := squeeze_zero_norm' he hu
  have hz' : ContinuousWithinAt (fun t => t * F t) (Ici 0) 0 :=
    continuousWithinAt_Ioi_iff_Ici.mp (by simpa [ContinuousWithinAt] using hz)
  intro t ht
  by_cases ht0 : t = 0
  · subst t
    exact hz'.mono Icc_subset_Ici_self
  · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    exact (continuousAt_id.mul (hF.continuousAt (isOpen_Ioi.mem_nhds htp))).continuousWithinAt

/-- If H'=B-G with G nonnegative, logarithmically controlled H and B give
integrability of tG all the way down to zero. The primitive argument uses the
actual derivative, not merely a bounded or formal real integral. -/
theorem weighted_energy_intervalIntegrable_of_identity {H B G : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hH : ContinuousOn H (Ioi 0)) (hB : ContinuousOn B (Ioi 0))
    (hHi : IntervalIntegrable H volume 0 T) (hBi : IntervalIntegrable B volume 0 T)
    (hweighted : ContinuousOn (fun t => t * H t) (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt H (B t - G t) t)
    (hG : ∀ t ∈ Ioo 0 T, 0 ≤ G t) : IntervalIntegrable (fun t => t * G t) volume 0 T := by
  let F := fun t => H t + t * B t
  have hi : IntervalIntegrable F volume 0 T :=
    hHi.add (hBi.continuousOn_mul continuousOn_id)
  have hc : ContinuousOn F (Ioi 0) := hH.add (continuousOn_id.mul hB)
  let J := fun t => (∫ s in (0 : ℝ)..t, F s) - t * H t
  have hJ : ContinuousOn J (Icc 0 T) := by
    have hp := continuousOn_primitive_interval' hi left_mem_uIcc
    rw [uIcc_of_le hT.le] at hp
    exact hp.sub hweighted
  have hd (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt J (t * G t) t := by
    have hit : IntervalIntegrable F volume 0 t := hi.mono_set (by
      rw [uIcc_of_le ht.1.le, uIcc_of_le hT.le]
      exact Icc_subset_Icc le_rfl ht.2.le)
    have hp := integral_hasDerivAt_right hit
      (hc.stronglyMeasurableAtFilter isOpen_Ioi t ht.1)
      (hc.continuousAt (isOpen_Ioi.mem_nhds ht.1))
    apply (hp.sub ((hasDerivAt_id t).mul (hderiv t ht))).congr_deriv
    dsimp only [F, id]
    ring
  have he := integrableOn_deriv_of_nonneg hJ hd
    (fun t ht => mul_nonneg ht.1.le (hG t ht))
  refine ⟨he, ?_⟩
  simp only [Ioc_eq_empty_of_le hT.le, integrableOn_empty]

end RicciFlow.Analysis

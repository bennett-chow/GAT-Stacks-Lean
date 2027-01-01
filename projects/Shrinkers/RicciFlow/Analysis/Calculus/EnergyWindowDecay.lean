/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.OneSidedAbsoluteContinuity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Monotone

/-! # Dissipation comparison between overlapping positive-time windows

The inequality `e(t) <= t e'(t)` makes `e(t)/t` nondecreasing. For bounded
nonnegative energy with `e'=k H`, it controls dissipation on `(a,c)` by
`c/(b-d)` times dissipation on `(d,b)`, where `a <= d <= c < b`.
Only local absolute continuity inside the open time interval is assumed.
In particular, no initial trace at the larger endpoint is supplied.

For the projected cylinder residual, backward time has `k=2`, `b=8`, `c=2`,
`a=1/5` and `d=4/5`, giving factor `5/18`, hence also `1/3`. This file is real analysis: the
actual geometric energy identity and Hessian coercivity are separate inputs.
-/

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology

namespace RicciFlow.Analysis

/-- A local absolutely continuous superlinear-growth inequality implies
monotonicity of the energy divided by positive time. -/
theorem monotoneOn_div_id_of_le_mul_deriv {e : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a)
    (he : ∀ c d, a < c → c ≤ d → d < b → AbsolutelyContinuousOnInterval e c d)
    (hd : ∀ᵐ t, t ∈ Ioo a b → e t ≤ t * deriv e t) :
    MonotoneOn (fun t => e t / t) (Ioo a b) := by
  intro c hc d hdmem hcd
  have hc0 : 0 < c := ha.trans_lt hc.1
  have hd0 : 0 < d := hc0.trans_le hcd
  have hecd := he c d hc.1 hcd hdmem.2
  have hinv : AbsolutelyContinuousOnInterval (fun t : ℝ => t⁻¹) c d :=
    (contDiffOn_id.inv fun t ht =>
      ne_of_gt ((lt_min hc0 hd0).trans_le ht.1)).absolutelyContinuousOnInterval
  have hac : AbsolutelyContinuousOnInterval (fun t => e t / t) c d := by
    simpa only [div_eq_mul_inv] using hecd.fun_mul hinv
  have hmono : MonotoneOn (fun t => e t / t) (uIcc c d) := by
    apply hac.monotoneOn_of_deriv_nonneg_ae
    filter_upwards [hecd.ae_differentiableAt, hd] with t ht hdiff hmem
    have htm : t ∈ Ioo a b := by
      rw [uIcc_of_le hcd] at hmem
      exact ⟨hc.1.trans_le hmem.1, hmem.2.trans_lt hdmem.2⟩
    have ht0 : 0 < t := ha.trans_lt htm.1
    change 0 ≤ deriv (e / id) t
    rw [((ht hmem).hasDerivAt.div (hasDerivAt_id t) ht0.ne').deriv]
    simp only [id_eq, mul_one]
    exact div_nonneg (sub_nonneg.mpr (by simpa only [mul_comm] using hdiff htm)) (sq_nonneg t)
  exact hmono left_mem_uIcc right_mem_uIcc hcd

/-- Ratio monotonicity compares energy differences on overlapping windows,
using a left limit at the larger endpoint. -/
theorem energy_window_difference_le_of_ratio_growth {e : ℝ → ℝ} {a b c d L : ℝ}
    (ha : 0 < a) (hac : a < c) (hcb : c < b) (had : a ≤ d) (hdc : d ≤ c)
    (hea : 0 ≤ e a)
    (he : MonotoneOn (fun t => e t / t) (Ico a b))
    (hL : Tendsto e (𝓝[<] b) (𝓝 L)) :
    e c - e a ≤ c / (b - d) * (L - e d) := by
  have hc0 : 0 < c := ha.trans hac
  have hb0 : 0 < b := hc0.trans hcb
  have hd0 : 0 < d := ha.trans_le had
  have hc : c ∈ Ico a b := ⟨hac.le, hcb⟩
  have hd : d ∈ Ico a b := ⟨had, hdc.trans_lt hcb⟩
  have hcL : e c / c ≤ L / b := by
    apply ge_of_tendsto (hL.div
      (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds) hb0.ne')
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hcb).filter_mono nhdsWithin_le_nhds] with t htb hct
    exact he hc ⟨hac.le.trans hct.le, htb⟩ hct.le
  have hcLb : b * e c ≤ c * L := by
    nlinarith [(div_le_div_iff₀ hc0 hb0).mp hcL]
  have hdc' := (div_le_div_iff₀ hd0 hc0).mp (he hd hc hdc)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sub_pos.mpr (hdc.trans_lt hcb))).mpr
  nlinarith [mul_nonneg (sub_pos.mpr (hdc.trans_lt hcb)).le hea]


/-- The ratio-growth inequality controls the actual integral of the derivative
on overlapping windows, including integrability up to the missing endpoint. -/
theorem integral_deriv_window_le_of_le_mul_deriv {e : ℝ → ℝ} {l a b c d L : ℝ}
    (hl : 0 ≤ l) (hla : l < a) (hac : a < c) (hcb : c < b) (had : a ≤ d) (hdc : d ≤ c)
    (he0 : ∀ t ∈ Ioo l b, 0 ≤ e t)
    (he : ∀ u v, l < u → u ≤ v → v < b → AbsolutelyContinuousOnInterval e u v)
    (hd : ∀ᵐ t, t ∈ Ioo l b → e t ≤ t * deriv e t)
    (hL : Tendsto e (𝓝[<] b) (𝓝 L)) :
    IntegrableOn (deriv e) (Ioo a b) ∧
      (∫ t in Ioo a c, deriv e t) ≤ c / (b - d) * (∫ t in Ioo d b, deriv e t) := by
  have ha : 0 < a := hl.trans_lt hla
  have hmono := monotoneOn_div_id_of_le_mul_deriv hl he hd
  have hpos : ∀ᵐ t, t ∈ Ioo l b → 0 ≤ deriv e t := by
    filter_upwards [hd] with t ht htm
    have he_t := he0 t htm
    have hd_t := ht htm
    nlinarith [hl.trans_lt htm.1]
  have hft (x : ℝ) (hx : l < x) (hxb : x < b) :=
    integrableOn_deriv_and_integral_eq_sub_left_limit hxb
      (fun y hy => he x y hx hy.1.le hy.2)
      (by
        filter_upwards [hpos] with t ht htm
        exact ht ⟨hx.trans htm.1, htm.2⟩) hL
  have hsmall : (∫ t in Ioo a c, deriv e t) = e c - e a := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hac.le]
    exact (he a c hla hac.le hcb).integral_deriv_eq_sub
  have hdiff := energy_window_difference_le_of_ratio_growth ha hac hcb had hdc
    (he0 a ⟨hla, hac.trans hcb⟩)
    (hmono.mono (fun t ht => ⟨hla.trans_le ht.1, ht.2⟩)) hL
  refine ⟨(hft a hla (hac.trans hcb)).1, ?_⟩
  rw [hsmall, (hft d (hla.trans_le had) (hdc.trans_lt hcb)).2]
  exact hdiff

/-- Bounded nonnegative energy and a coercive dissipation identity imply a
window comparison for the dissipation itself. Its full-interval integrability
and the finite one-sided energy limit are derived rather than supplied. -/
theorem integral_window_le_of_energy_coercivity {e H : ℝ → ℝ} {l a b c d k : ℝ}
    (hl : 0 ≤ l) (hla : l < a) (hac : a < c) (hcb : c < b) (had : a ≤ d) (hdc : d ≤ c)
    (hk : 0 < k) (he0 : ∀ t ∈ Ioo l b, 0 ≤ e t)
    (he : ∀ u v, l < u → u ≤ v → v < b → AbsolutelyContinuousOnInterval e u v)
    (hflux : ∀ᵐ t, t ∈ Ioo l b → deriv e t = k * H t)
    (hcoerc : ∀ᵐ t, t ∈ Ioo l b → e t ≤ k * t * H t)
    (hbounded : BddAbove (e '' Ioo l b)) :
    IntegrableOn H (Ioo a b) ∧
      (∫ t in Ioo a c, H t) ≤ c / (b - d) * (∫ t in Ioo d b, H t) := by
  have hd : ∀ᵐ t, t ∈ Ioo l b → e t ≤ t * deriv e t := by
    filter_upwards [hflux, hcoerc] with t hf hc ht
    rw [hf ht]
    simpa only [mul_assoc, mul_left_comm] using hc ht
  have hpos : ∀ᵐ t, t ∈ Ioo l b → 0 ≤ deriv e t := by
    filter_upwards [hd] with t ht htm
    have he_t := he0 t htm
    have hd_t := ht htm
    nlinarith [hl.trans_lt htm.1]
  have hemono : MonotoneOn e (Ioo l b) := by
    intro x hx y hy hxy
    have hm := (he x y hx.1 hxy hy.2).monotoneOn_of_deriv_nonneg_ae (by
      filter_upwards [hpos] with t ht htm
      rw [uIcc_of_le hxy] at htm
      exact ht ⟨hx.1.trans_le htm.1, htm.2.trans_lt hy.2⟩)
    exact hm left_mem_uIcc right_mem_uIcc hxy
  have hL := MonotoneOn.tendsto_nhdsWithin_Ioo_left
    (nonempty_Ioo.mpr (hla.trans (hac.trans hcb))) hemono hbounded
  obtain ⟨hi, hw⟩ := integral_deriv_window_le_of_le_mul_deriv hl hla hac hcb had hdc
    he0 he hd hL
  have hHi : IntegrableOn H (Ioo a b) := by
    apply (hi.div_const k).congr
    change ∀ᵐ t ∂volume.restrict (Ioo a b), deriv e t / k = H t
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hflux] with t ht htm
    rw [ht ⟨hla.trans htm.1, htm.2⟩]
    exact mul_div_cancel_left₀ (H t) hk.ne'
  have hpair (x y : ℝ) (hxy : Ioo x y ⊆ Ioo l b) :
      (∫ t in Ioo x y, deriv e t) = k * (∫ t in Ioo x y, H t) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    change ∀ᵐ t ∂volume.restrict (Ioo x y), deriv e t = k * H t
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hflux] with t ht htm
    exact ht (hxy htm)
  rw [hpair a c (fun t ht => ⟨hla.trans ht.1, ht.2.trans hcb⟩),
    hpair d b (fun t ht => ⟨(hla.trans_le had).trans ht.1, ht.2⟩)] at hw
  refine ⟨hHi, (mul_le_mul_iff_right₀ hk).mp ?_⟩
  calc
    k * (∫ t in Ioo a c, H t) ≤ c / (b - d) * (k * (∫ t in Ioo d b, H t)) := hw
    _ = k * (c / (b - d) * (∫ t in Ioo d b, H t)) := by ring

end RicciFlow.Analysis

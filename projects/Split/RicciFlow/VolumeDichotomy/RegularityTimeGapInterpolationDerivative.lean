/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityTimeGapInterpolation

/-! # Right derivatives of affine gap interpolation -/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- At a right accumulation point, the right gap endpoint converges to the
point along all approaching times, including times in complementary gaps. -/
theorem timeGapRight_tendsto_right {S : Set ℝ} (hS : IsCompact S) {t : ℝ}
    (hacc : t ∈ closure (S ∩ Ioi t)) :
    Tendsto (timeGapRight S) (𝓝[>] t) (𝓝 t) := by
  apply tendsto_order.mpr
  constructor
  · intro u hut
    obtain ⟨v, hv, _⟩ := Metric.mem_closure_iff.mp hacc 1 zero_lt_one
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds hv.2)] with s hs hsv
    exact hut.trans_le (hs.le.trans (timeGapRight_isLeast hS hv.1 hsv.le).1.2)
  · intro u htu
    obtain ⟨v, hv, hvu⟩ := Metric.mem_closure_iff.mp hacc (u - t) (sub_pos.mpr htu)
    have hvu' : v < u := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hv.2.le)] at hvu
      linarith
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hv.2)] with s hsv
    exact ((timeGapRight_isLeast hS hv.1 hsv.le).2 ⟨hv.1, show s ≤ v from hsv.le⟩).trans_lt hvu'

/-- The left endpoint also converges to a retained time from the right. -/
theorem timeGapLeft_tendsto_right {S : Set ℝ} (hS : IsCompact S) {t : ℝ}
    (ht : t ∈ S) : Tendsto (timeGapLeft S) (𝓝[>] t) (𝓝 t) := by
  apply tendsto_order.mpr
  constructor
  · intro u hut
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hut.trans_le ((timeGapLeft_isGreatest hS ht hs.le).2 ⟨ht, show t ≤ s from hs.le⟩)
  · intro u htu
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds htu)] with s hs hsu
    exact (timeGapLeft_isGreatest hS ht hs.le).1.2.trans_lt hsu

/-- The interpolant inherits the right derivative from the original function
at every right accumulation point of the retained set. Differentiability is
needed only within the retained set, and the proof includes `leftEndpoint=t`. -/
theorem timeGapInterpolate_hasDerivWithinAt_right_accumulation
    {S : Set ℝ} (hS : IsCompact S) {F : ℝ → ℝ} {t d : ℝ}
    (ht : t ∈ S) (hacc : t ∈ closure (S ∩ Ioi t))
    (hF : HasDerivWithinAt F d S t) :
    HasDerivWithinAt (timeGapInterpolate S F) d (Ioi t) t := by
  apply HasDerivWithinAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have hleft := timeGapLeft_tendsto_right hS ht
  have hright := timeGapRight_tendsto_right hS hacc
  obtain ⟨b, hb, _⟩ := Metric.mem_closure_iff.mp hacc 1 zero_lt_one
  have hleftS : ∀ᶠ s in 𝓝[>] t, timeGapLeft S s ∈ S := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (timeGapLeft_isGreatest hS ht hs.le).1.1
  have hrightS : ∀ᶠ s in 𝓝[>] t, timeGapRight S s ∈ S := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hb.2)] with s hs
    exact (timeGapRight_isLeast hS hb.1 hs.le).1.1
  have hl := (tendsto_nhdsWithin_iff.mpr ⟨hleft, hleftS⟩).eventually
    (hF.isLittleO.def hε)
  have hr := (tendsto_nhdsWithin_iff.mpr ⟨hright, hrightS⟩).eventually
    (hF.isLittleO.def hε)
  have hf' : ∀ᶠ s in 𝓝[>] t, s ∈ S →
      |F s - F t - d * (s - t)| ≤ ε * |s - t| := by
    have hf := hF.isLittleO.def hε
    rw [eventually_nhdsWithin_iff] at hf ⊢
    filter_upwards [hf] with s hs _ hsS
    simpa only [Real.norm_eq_abs, smul_eq_mul, mul_comm d] using hs hsS
  filter_upwards [hl, hr, hf', self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hb.2)] with s hls hrs hfs hts hsb
  simp only [Real.norm_eq_abs, smul_eq_mul, timeGapInterpolate_of_mem ht]
  by_cases hsS : s ∈ S
  · simpa only [timeGapInterpolate_of_mem hsS, mul_comm d] using hfs hsS
  · obtain ⟨_, _, htl, hls', hsr, _⟩ :=
      timeGap_bracket hS ht hb.1 ⟨hts.le, hsb.le⟩
    obtain ⟨hls'', hsr'⟩ := timeGap_strict_bracket hS ht hb.1 ⟨hts.le, hsb.le⟩ hsS
    have hlb : |F (timeGapLeft S s) - F t - d * (timeGapLeft S s - t)| ≤
        ε * (timeGapLeft S s - t) := by
      simpa only [Real.norm_eq_abs, smul_eq_mul, mul_comm d,
        abs_of_nonneg (sub_nonneg.mpr htl)] using hls
    have hrb : |F (timeGapRight S s) - F t - d * (timeGapRight S s - t)| ≤
        ε * (timeGapRight S s - t) := by
      simpa only [Real.norm_eq_abs, smul_eq_mul, mul_comm d,
        abs_of_nonneg (sub_nonneg.mpr (hts.le.trans hsr))] using hrs
    simpa only [timeGapInterpolate, ite_eq_right hsS, mul_comm d,
      abs_of_nonneg (sub_nonneg.mpr (show t ≤ s from hts.le))] using
      timeGapAffine_remainder_bound F hls' hsr (hls''.trans hsr') hlb hrb

end RicciFlow.VolumeDichotomy

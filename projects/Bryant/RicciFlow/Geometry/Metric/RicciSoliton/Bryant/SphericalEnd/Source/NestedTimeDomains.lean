/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.WeakDiagonalScales
import RicciFlow.Bamler.MetricFlow.TangentFlowLimit

/-! # Regular times in an actual two-stage tangent of a finite-time flow

The original time interval has finite length. Arbitrarily deep compact
windows at the second stage therefore force the product of the two length
dilations to diverge, even when the second indices have been chosen by the
metric-flow tangent-of-a-limit theorem.
-/
open Set Filter Bamler
open scoped Topology NNReal
noncomputable section
namespace BryantBlueprint
universe u
open MetricFlow MetricFlowPair

/-- Every fixed strictly negative time belongs eventually to the actual
first-stage pointed past. The terminal time of a pointed past is excluded. -/
theorem eventually_mem_rescaledPointedPair_times
    {T : ℝ} {F : MetricFlow.{u} (Ico 0 T)} {t : ℕ → Ico 0 T}
    {p : ∀ n, F.Slice (t n)} {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)]
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))}
    (hc : FConvergesOnCompactIntervals (fun n => F.rescaledPointedPair (t n) (p n) (l n)) P)
    (s : Iio (0 : ℝ)) :
    ∀ᶠ n in atTop, (s : ℝ) ∈ (F.rescaledPointedPair (t n) (p n) (l n)).times := by
  have hn := eventually_preTime_mem_regular_of_FConverges hc (-(s : ℝ))
  filter_upwards [hn] with n h
  apply mem_shiftTimes.mpr
  have hreg := h s (by simpa only [neg_neg] using (show (s : ℝ) ∈ Icc (s : ℝ) 0 from
    ⟨le_rfl, le_of_lt s.2⟩))
  exact ⟨⟨hreg.1.le, hreg.2⟩, add_lt_of_neg_right _ (div_neg_of_neg_of_pos s.2 sq_scale_pos)⟩

/-- Nested rescaled time domains of an actual closed flow, expressed in the
physical units of its two successive dilations. -/
abbrev nestedTimeDomain (T t s : ℝ) (l d : ℝ≥0) : Set ℝ :=
  parabolicTimes (parabolicTimes (Ico 0 T ∩ Iic t) l (-((l : ℝ) ^ 2 * t)) ∩ Iic s) d
    (-((d : ℝ) ^ 2 * s))

/-- If the nested domains eventually contain every finite window in the closed
past, their physical scales diverge and all compact windows have positive
preimage times, strictly before the finite terminal time. -/
theorem regular_windows_of_nested_time_domains
    {T s : ℝ} (hs : s ≤ 0) (t : ℕ → Ico 0 T) (l d : ℕ → ℝ≥0)
    [∀ n, NeZero (l n)] [∀ n, NeZero (d n)]
    (hw : ∀ K : ℝ, 0 < K → ∀ᶠ n in atTop, -K ∈ nestedTimeDomain T (t n) s (l n) (d n)) :
    Tendsto (fun n => (d n : ℝ) * (l n : ℝ)) atTop atTop ∧
    ∀ K : ℝ, ∀ᶠ n in atTop, ∀ r ∈ Icc (-K) 0,
      (t n : ℝ) + s / (l n : ℝ) ^ 2 + r / ((d n : ℝ) * (l n : ℝ)) ^ 2 ∈ Ioo 0 T := by
  have hT : 0 < T := (t 0).2.1.trans_lt (t 0).2.2
  let c (n : ℕ) := (d n : ℝ) * (l n : ℝ)
  let τ (n : ℕ) := (t n : ℝ) + s / (l n : ℝ) ^ 2
  have hc (n : ℕ) : 0 < c n := mul_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne _)))
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne _)))
  have hτ (n : ℕ) : τ n < T :=
    (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs (sq_nonneg _))).trans_lt (t n).2.2
  have depth (K : ℝ) (hK : 0 < K) : ∀ᶠ n in atTop, K ≤ c n ^ 2 * τ n := by
    filter_upwards [hw K hK] with n hn
    have h := (mem_shiftTimes.mp (mem_shiftTimes.mp hn).1).1.1
    have hi : 0 ≤ τ n + -K / c n ^ 2 := by
      dsimp [τ, c]
      convert h using 1
      ring
    rw [mul_comm]
    apply (div_le_iff₀ (sq_pos_of_pos (hc n))).mp
    linarith [show 0 ≤ τ n + -(K / c n ^ 2) by rwa [neg_div] at hi]
  constructor
  · rw [tendsto_atTop]
    intro A
    let B := max A 1
    have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
    filter_upwards [depth (B ^ 2 * T) (mul_pos (sq_pos_of_pos hB) hT)] with n hn
    have hlt := hn.trans_lt (mul_lt_mul_of_pos_left (hτ n) (sq_pos_of_pos (hc n)))
    exact (le_max_left A 1).trans (by nlinarith [hc n, mul_lt_mul_iff_left₀ hT |>.mp hlt])
  · intro K
    let B := max K 0 + 1
    have hB : 0 < B := by dsimp [B]; linarith [le_max_right K 0]
    have hKB : K < B := by dsimp [B]; linarith [le_max_left K 0]
    filter_upwards [depth B hB] with n hn r hr
    change τ n + r / c n ^ 2 ∈ Ioo 0 T
    refine ⟨?_, (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hr.2
      (sq_nonneg _))).trans_lt (hτ n)⟩
    have hd := (div_lt_iff₀ (sq_pos_of_pos (hc n))).mpr
      (show -r < τ n * c n ^ 2 by rw [mul_comm]; linarith [hr.1])
    rwa [neg_div, neg_lt_iff_pos_add] at hd

end BryantBlueprint

/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.StaticDisk
import RicciFlow.Analysis.Elliptic.StaticClock
import RicciFlow.Analysis.Elliptic.ParabolicPole
import RicciFlow.Analysis.Elliptic.PositiveGrid
import Mathlib.Analysis.Normed.Group.Bounded

/-! # A continuous lower comparison starting at any positive time -/

open Set Filter Real
open scoped Topology

namespace Complex

variable {X : Type*} [TopologicalSpace X] {w ℓ : X → ℝ}
  {F D : ℝ × X → ℝ} {n : ℕ} {a b m M t d : ℝ}

private theorem weight_range (ha : 0 < a) (hat : a ≤ t) (ht : t ≤ b / 2) :
    (t - a) / (b - a) ∈ Icc (0 : ℝ) (1 / 2) := by
  have len : 0 < b - a := by linarith
  exact ⟨div_nonneg (sub_nonneg.mpr hat) len.le, (div_le_iff₀ len).mpr (by linarith)⟩

/-- A pole of weight d allows a comparison entirely on the regular locus.
The reference time b need not lie in the smooth time interval. -/
theorem HasRegularTimes.static_barrier (sol : HasRegularTimes b F D)
    (ha : 0 < a) (hat : a < t) (ht : t ≤ b / 2) (hM : 0 ≤ M)
    (bound : ∀ r ∈ Icc a t, ∀ x, |F (r, x)| ≤ M)
    (cw : Continuous w) (bw : ∀ x, |w x| ≤ M)
    (pole : Continuous ℓ) (neg : ∀ x, ℓ x ≤ 0) (compact : ∀ r, IsCompact {x | r ≤ ℓ x})
    (data : ∀ r ∈ Ioc a t, HasStaticTimeForms n a r b m F D w ℓ)
    (hd : 0 < d) (cap : d ≤ 1 / 2) :
    ∀ x, staticGap a t ((t - a) / (b - a)) d F w ℓ x +
      lowerClock n (4 * M / b + 2 * n * Real.log b - m + 1) (t - a) - d * M ≤ 0 := by
  let C := 4 * M / b + 2 * n * Real.log b - m + 1
  let s := fun r : ℝ => (r - a) / (b - a)
  let u := fun z : ℝ × X =>
    staticGap a z.1 (s z.1) d F w ℓ z.2 + lowerClock n C (z.1 - a) - d * M
  have proper (r) (hr : r ∈ Icc a t) : r ∈ Ioo 0 b :=
    ⟨ha.trans_le hr.1, by linarith [hr.2]⟩
  have atA : a ∈ Icc a t := ⟨le_rfl, hat.le⟩
  have fa : Continuous (fun x => F (a, x)) :=
    sol.values.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨proper a atA, mem_univ x⟩)
  have clock : Continuous (fun r => lowerClock n C (r - a)) :=
    (continuous_lowerClock n C).comp (continuous_id.sub continuous_const)
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := a) (b := t)).exists_bound_of_continuousOn
    clock.continuousOn
  have cu : ContinuousOn u (Icc a t ×ˢ univ) := by
    have cv : ContinuousOn F (Icc a t ×ˢ univ) :=
      sol.values.mono (fun _ hz => ⟨proper _ hz.1, hz.2⟩)
    have fx : Continuous (fun z : ℝ × X => F (a, z.2)) := fa.comp continuous_snd
    have cs : Continuous (fun z : ℝ × X => s z.1) :=
      (continuous_fst.sub continuous_const).div_const _
    have h₁ := (((continuous_const (y := (1 : ℝ))).sub cs).sub (continuous_const (y := d))).mul fx
    have h₂ := cs.mul (cw.comp (continuous_snd : Continuous (fun z : ℝ × X => z.2)))
    have h₃ := (continuous_const (y := d)).mul
      (pole.comp (continuous_snd : Continuous (fun z : ℝ × X => z.2)))
    exact (((((h₁.add h₂).add h₃).continuousOn.sub cv).add
      (clock.comp continuous_fst).continuousOn).sub continuousOn_const)
  refine parabolic_comparison_of_pole (M := 2 * M + R) hat.le hd compact cu ?_ ?_ ?_
  · intro x
    have hp := mul_nonpos_of_nonneg_of_nonpos hd.le (neg x)
    have hf := mul_le_mul_of_nonneg_left (abs_le.mp (bound a atA x)).1 hd.le
    simp only [u, staticGap, s, sub_self, zero_div, lowerClock_zero]
    linarith
  · intro r hr x
    have range : s r ∈ Icc 0 (1 / 2) := weight_range ha hr.1 (hr.2.trans ht)
    have costs := mul_le_mul_of_nonneg_left (abs_le.mp (bound a atA x)).2
      (show 0 ≤ 1 - s r - d by linarith [range.2])
    have ref := mul_le_mul_of_nonneg_left (abs_le.mp (bw x)).2 range.1
    have inc : lowerClock n C (r - a) ≤ R :=
      (le_abs_self _).trans (by simpa using hR r hr)
    unfold u staticGap
    dsimp only
    linarith [(abs_le.mp (bound r hr x)).1, mul_nonneg hd.le hM]
  intro r hr x high
  have rr : r ∈ Icc a t := ⟨hr.1.le, hr.2⟩
  have hp : 0 < s r := div_pos (sub_pos.mpr hr.1) (by linarith [hr.1, hr.2])
  have range : s r ∈ Icc 0 (1 / 2) := weight_range ha rr.1 (hr.2.trans ht)
  have time : r = a + s r * (b - a) := by
    unfold s
    rw [div_mul_cancel₀ _ (by linarith [hr.1, hr.2] : b - a ≠ 0)]
    ring
  have top : IsMaxOn (staticGap a r (s r) d F w ℓ) univ x := by
    intro y hy
    have hyx : u (r, y) ≤ u (r, x) := high hy
    dsimp only [u] at hyx
    change staticGap a r (s r) d F w ℓ y ≤ staticGap a r (s r) d F w ℓ x
    linarith
  have order := (data r hr).rate hp hd.le (by linarith [range.2]) time top
  have rate := static_gap_rate_neg n ha hr.1 (hr.2.trans ht) hM (bound a atA x) (bw x) order
  refine ⟨_, rate, ?_⟩
  exact (hasDerivAt_static_gap (u := F (a, x)) (v := w x) (p := ℓ x) (d := d)
    (b := b) (C := C) n hr.1 (sol.deriv r (proper _ rr) x)).sub_const (d * M)

end Complex

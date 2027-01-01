/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.PoleMaximum
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # One-sided comparison at a positive time -/

open Set Filter
open scoped Topology

/-- At a maximum the left difference quotients are nonnegative.
The observation may be at the right endpoint. -/
theorem IsMaxOn.left_rate_nonneg {f : ℝ → ℝ} {a t r v : ℝ}
    (high : IsMaxOn f (Icc a t) r) (ha : a < r) (ht : r ≤ t)
    (rate : HasDerivAt f v r) : 0 ≤ v := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp rate).1
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha)] with s hs lo
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (high ⟨le_of_lt lo, (le_of_lt hs).trans ht⟩))
    (sub_nonpos.mpr (le_of_lt hs))

/-- A negative exhaustion keeps a positive space-time maximum away
from deleted points. Only a spatial maximum needs a strict rate test. -/
theorem parabolic_comparison_of_pole {X : Type*} [TopologicalSpace X]
    {ℓ : X → ℝ} {a t d M : ℝ} {u : ℝ × X → ℝ} (hat : a ≤ t) (hd : 0 < d)
    (compact : ∀ c, IsCompact {x | c ≤ ℓ x})
    (cont : ContinuousOn u (Icc a t ×ˢ univ)) (start : ∀ x, u (a, x) ≤ 0)
    (bound : ∀ r ∈ Icc a t, ∀ x, u (r, x) ≤ M + d * ℓ x)
    (rate : ∀ r ∈ Ioc a t, ∀ x, IsMaxOn (fun y => u (r, y)) univ x →
      ∃ v : ℝ, v < 0 ∧ HasDerivAt (fun s => u (s, x)) v r) :
    ∀ x, u (t, x) ≤ 0 := by
  intro y
  by_contra! hy
  let K := {x | -M / d ≤ ℓ x}
  have inside (r) (hr : r ∈ Icc a t) (x) (pos : 0 < u (r, x)) : x ∈ K :=
    (div_le_iff₀ hd).mpr (by linarith [bound r hr x, mul_comm d (ℓ x)])
  have endMem : t ∈ Icc a t := ⟨hat, le_rfl⟩
  have kc : IsCompact (Icc a t ×ˢ K) := isCompact_Icc.prod (compact _)
  obtain ⟨⟨r, x⟩, ⟨hr, hx⟩, high⟩ := kc.exists_isMaxOn
    ⟨(t, y), endMem, inside t endMem y hy⟩ (cont.mono (prod_mono_right (subset_univ K)))
  have pos := hy.trans_le (high (show (t, y) ∈ Icc a t ×ˢ K from ⟨endMem, inside t endMem y hy⟩))
  have after : a < r := lt_of_le_of_ne hr.1 fun e => (start x).not_gt (e.symm ▸ pos)
  have spatial : IsMaxOn (fun z => u (r, z)) univ x := by
    intro z _
    by_cases hp : 0 < u (r, z)
    · exact high (show (r, z) ∈ Icc a t ×ˢ K from ⟨hr, inside r hr z hp⟩)
    exact (not_lt.mp hp).trans pos.le
  obtain ⟨v, hv, der⟩ := rate r ⟨after, hr.2⟩ x spatial
  have temporal : IsMaxOn (fun s => u (s, x)) (Icc a t) r :=
    fun s hs => high (show (s, x) ∈ Icc a t ×ˢ K from ⟨hs, hx⟩)
  exact hv.not_ge (temporal.left_rate_nonneg after hr.2 der)

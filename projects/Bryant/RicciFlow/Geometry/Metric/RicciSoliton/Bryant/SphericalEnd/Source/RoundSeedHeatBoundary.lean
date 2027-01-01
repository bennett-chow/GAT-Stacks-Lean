/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Group.Continuity

/-! # Joint continuity at the initial time from a uniform linear error -/
noncomputable section
open Set Filter Topology
open scoped Topology

/-- Extend joint continuity to the initial edge of a time slab. -/
theorem continuousWithinAt_prod_initial_of_linear_error {X : Type*} [TopologicalSpace X]
    {w : ℝ → X → ℝ} {f : X → ℝ} (hf : Continuous f) {a b L : ℝ} (x : X)
    (hinit : w a x = f x) (h : ∀ r ∈ Icc a b, ∀ y, |w r y - f y| ≤ L * (r - a)) :
    ContinuousWithinAt (fun p : ℝ × X => w p.1 p.2) (Icc a b ×ˢ univ) (a, x) := by
  let l := 𝓝[Icc a b ×ˢ (univ : Set X)] (a, x)
  have hbound : ∀ᶠ p : ℝ × X in l, |w p.1 p.2 - f p.2| ≤ L * (p.1 - a) :=
    by
      filter_upwards [show ∀ᶠ p : ℝ × X in l, p ∈ Icc a b ×ˢ univ from self_mem_nhdsWithin]
        with p hp
      exact h p.1 hp.1 p.2
  have hL : Tendsto (fun p : ℝ × X => L * (p.1 - a)) l (𝓝 0) := by
    have hcont : Continuous (fun p : ℝ × X => L * (p.1 - a)) :=
      continuous_const.mul (continuous_fst.sub continuous_const)
    simpa using (hcont.continuousAt (x := (a, x))).tendsto.mono_left (y := l) nhdsWithin_le_nhds
  have hzero := squeeze_zero_norm' (f := fun p : ℝ × X => w p.1 p.2 - f p.2)
    (by simpa only [Real.norm_eq_abs] using hbound) hL
  have hx : Tendsto (fun p : ℝ × X => f p.2) l (𝓝 (f x)) :=
    (hf.comp continuous_snd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [ContinuousWithinAt, hinit, zero_add, sub_add_cancel] using hzero.add hx
